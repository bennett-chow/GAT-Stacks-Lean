/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import DifferentialGeometry.Geometry.Measure.LocalIsometry
import RicciFlow.VolumeDichotomy.ClosedOriginalAncientChartMetric
import RicciFlow.VolumeDichotomy.ClosedOriginalWindowDensityFloor

/-! # Kernel-weighted square mass and positive densities on the ancient atlas -/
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
theorem original_strict_past_signed_square_mass (σ : ℕ → ℕ)
    (K : ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅)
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
  filter_upwards [P.original_strict_past_physical_pullback_metric σ K, hB] with i hgeom htotal
  obtain ⟨he,geom⟩ := hgeom
  refine ⟨he, ?_⟩
  intro t ht W _ _
  obtain ⟨hs,hpull⟩ := geom t ht.2
  let e (x : W) := ((K.chart i).slice ⟨t,hs⟩ (K.toCarrier i x.val)).val
  obtain ⟨hd,hi,metric⟩ := hpull W
  have times := (K.chart i).times_subset hs
  have hth : t < h := times.1.2
  have hlow : -((P.depth (σ i) : ℝ) + 1) < t := times.1.1
  have hk := forall_isEvolvingHeatKernel_heatKernelOverOfLocallySmooth (P.metric (σ i))
    ordConnected_Icc (P.ricciFlow (σ i)).locallySmooth t ⟨hlow.le, hth.le⟩ h
      ⟨hlow.le.trans hth.le, le_rfl⟩ hth.le
  have hc : Continuous (P.sliceKernelDensity t (σ i)) :=
    (hk.smooth.contMDiff_spatial le_rfl hth le_rfl).continuous.comp
      (continuous_const.prodMk continuous_id)
  simp only [F,w,SmoothConvergence.pullFun,dite_eq_left hs,RegularChart.toSpaceTime_time,
    RegularChart.toSpaceTime_point]
  refine ⟨hc.comp hd.contMDiff.continuous,?_⟩
  let d (y : N) := ENNReal.ofReal (f i t y ^ 2 * P.sliceKernelDensity t (σ i) y)
  let G := P.metric (σ i) t
  change (∫⁻ x : W, d (e x) ∂_) ≤ ENNReal.ofReal B
  rw [← metric]
  have eqn := DifferentialGeometry.Geometry.Measure.setLIntegral_image_of_injective_local_isometry
    (localPullMetric G e hd) G e hd hi (fun _ _ _ => localPullMetric_inner _ _ _ _ _ _)
    (univ : Set W) d
  simp only [Measure.restrict_univ] at eqn
  exact eqn.symm.le.trans ((setLIntegral_le_lintegral _ _).trans (htotal t ht.1))

/-- The physical densities stay uniformly positive on every compact subset
of a member of the ancient atlas. -/
theorem original_strict_past_actual_density_lower_on_compact (full : Q.times = Iic h)
    (hH : Q.flow.IsHConcentrated (Bamler.SmoothFlow.bamlerHn (Module.finrank ℝ E)))
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (K : ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅)
    (C : Set (ℝ × K.lim.Carrier)) (hC : IsCompact C) (hin : ∀ z ∈ C, z.1 ∈ interior K.lim.times) :
    ∃ m > 0, ∀ᶠ i in atTop, ∀ z ∈ C, ∃ ht : z.1 ∈ (K.chart i).times,
      m ≤ P.sliceKernelDensity z.1 (σ i) ((K.chart i).slice ⟨z.1, ht⟩ (K.toCarrier i z.2)).val := by
  let R := P.originalOpenPairs none
  have hI := (P.original_strict_past_setting full hH).ordConnected_times none
  obtain ⟨m, hm, _, he⟩ := closedRegularChart_eventual_positive_density R hI K.lim _
    (P.original_strict_past_actual_density_converges full hH σ hσ K) C hC hin
  refine ⟨m, hm, ?_⟩
  filter_upwards [he, K.eventually_embedding] with i hi hem z hz
  have ht := hem.1 (interior_subset (hin z hz))
  exact ⟨ht, by simpa only [dite_eq_left ht] using hi z hz⟩

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
