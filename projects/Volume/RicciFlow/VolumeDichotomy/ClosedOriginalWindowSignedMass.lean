/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalWindowSquareMass
import RicciFlow.VolumeDichotomy.RegularSliceCompactMass

/-! # Weighted square mass on the prescribed closed comparison maps -/
noncomputable section
open Set Filter TopologicalSpace MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff Topology ENNReal

universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
attribute [local instance] borelOf
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- Every temporal slice on this window uses the actual source scalar and
kernel density on one prescribed map. A single row threshold controls all
open spatial subdomains, without dependence on the size of their closures. -/
theorem original_window_signed_square_mass {a b : ℝ} (hbh : b ≤ h)
    (htimes : ∀ o, (restrictFamily P.poleRows (Ioo a b) o).times = Ioo a b)
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (K : ConvergenceChart (fun o => restrictFamily P.poleRows (Ioo a b) (o.map σ))
      ((restrictCorrespondence (P := P.poleRows) P.comparison (Ioo a b)).reindex (Option.map σ)) ∅)
    (f : ℕ → ℝ → N → ℝ) (J : Set ℝ) (B : ℝ) (hB : ∀ᶠ i in atTop, ∀ t ∈ J,
      (∫⁻ x, ENNReal.ofReal (f i t x ^ 2 * P.sliceKernelDensity t (σ i) x)
        ∂riemannianVolumeMeasure 𝓘(ℝ, E) N (P.metric (σ i) t)) ≤ ENNReal.ofReal B) :
    let F i := pullFun (K.chart i) (K.toCarrier i) (fun z => f i z.time z.point.val)
    let w i := pullFun (K.chart i) (K.toCarrier i)
      (fun z => P.sliceKernelDensity z.time (σ i) z.point.val)
    ∀ᶠ i in atTop, ∃ he : IsLocalDiffeomorph (𝓡 K.lim.dim) (𝓡 (K.chart i).dim) ∞ (K.toCarrier i),
      ∀ t ∈ J ∩ K.lim.times, ∀ (W : Opens K.lim.Carrier) [Nonempty W] [SigmaCompactSpace W],
        Continuous (fun x : W => w i (t, x.val)) ∧
        (∫⁻ x : W, ENNReal.ofReal (F i (t, x.val) ^ 2 * w i (t, x.val))
          ∂riemannianVolumeMeasure (𝓡 K.lim.dim) W
            ((localPullMetric ((K.chart i).metric t) (K.toCarrier i) he).restrictOpen W)) ≤
          ENNReal.ofReal B := by
  classical
  intro F w
  have hdepth : Tendsto (fun i => (P.depth (σ i) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (P.depth_tendsto.comp hσ.tendsto_atTop)
  filter_upwards [P.original_window_chart_mass_le hbh htimes σ hσ K, hB,
    hdepth.eventually (eventually_gt_atTop (-a))] with i hmass htotal hdeep
  obtain ⟨he, hmass⟩ := hmass
  refine ⟨he, ?_⟩
  intro t ht W _ _
  obtain ⟨hs, hcomp⟩ := hmass t ht.2
  have hw := (htimes none).le (K.lim.times_subset ht.2)
  have hth := hw.2.trans_le hbh
  let T := restrictFamily P.poleRows (Ioo a b) (some (σ i))
  have hop : IsOpen T.times := (htimes _).symm ▸ isOpen_Ioo
  have hl (s : T.times) : IsLeftAccumulationTime T.times s := by
    have hin : (s : ℝ) ∈ Ioo a b := (htimes _).le s.2
    exact isLeftAccumulationTime_of_Ioo_subset hin.1 (fun q hq =>
      (htimes _).ge ⟨hq.1, hq.2.trans hin.2⟩)
  let φ := (K.chart i).liftTimeRestrictionOfLeftAccumulation
    (F := (P.poleRows (some (σ i))).flow)
    (hJI := show T.times ⊆ (P.poleRows (some (σ i))).times from inter_subset_right)
    (hop.preimage continuous_subtype_val) hl
  have hlow : -((P.depth (σ i) : ℝ) + 1) < t := by linarith only [hdeep, hw.1]
  have hemb := closedActualSliceCoordinates_openEmbedding hh (P.depth (σ i)) (P.metric (σ i))
    (P.ricciFlow (σ i)) (P.pole (σ i)) φ ⟨t, hs⟩ hth hlow
  have hk := forall_isEvolvingHeatKernel_heatKernelOverOfLocallySmooth (P.metric (σ i))
    ordConnected_Icc (P.ricciFlow (σ i)).locallySmooth t ⟨hlow.le, hth.le⟩ h
      ⟨hlow.le.trans hth.le, le_rfl⟩ hth.le
  have hc : Continuous (P.sliceKernelDensity t (σ i)) :=
    (hk.smooth.contMDiff_spatial le_rfl hth le_rfl).continuous.comp
      (continuous_const.prodMk continuous_id)
  constructor
  · simp only [w, SmoothConvergence.pullFun, dite_eq_left hs, RegularChart.toSpaceTime_time,
      RegularChart.toSpaceTime_point]
    let e := closedActualSliceCoordinates hh (P.depth (σ i)) (P.metric (σ i)) (P.ricciFlow (σ i))
      (P.pole (σ i)) φ ⟨t, hs⟩ hth
    have hmap : Continuous (fun x : W => P.sliceKernelDensity t (σ i) (e (K.toCarrier i x.val))) :=
      hc.comp (hemb.continuous.comp (he.contMDiff.continuous.comp continuous_subtype_val))
    have heq (x : W) : e (K.toCarrier i x.val) = ((K.chart i).slice ⟨t, hs⟩
        (K.toCarrier i x.val)).val := rfl
    simpa only [heq] using hmap
  · have bound := (hcomp W univ (fun x => ENNReal.ofReal
        (f i t x ^ 2 * P.sliceKernelDensity t (σ i) x))).trans (htotal t ht.1)
    simpa only [F, w, SmoothConvergence.pullFun, dite_eq_left hs, RegularChart.toSpaceTime_time,
      RegularChart.toSpaceTime_point, Measure.restrict_univ] using bound

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
