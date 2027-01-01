/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedStageChartIntegral
import RicciFlow.VolumeDichotomy.ClosedOriginalAtlasWindow
import RicciFlow.Bamler.MetricFlow.RegularChartTimeLift
import RicciFlow.Bamler.MetricFlow.ConvergenceChart

/-! # Integral bounds on the original comparison atlas

The image lies in the ordinary source slice at the physical time. Thus a
global kernel-weighted square bound applies on every open chart subdomain
with the actual pulled metric, using a single tail for all times in the window.
-/
noncomputable section
open Set Filter TopologicalSpace MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open Bamler.MetricFlow.SmoothConvergence RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology ENNReal

universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
attribute [local instance] borelOf
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- The stage maps carry nonnegative integrals on every open subchart into the
global integral on the very same closed row. The row threshold is independent
of the time, subchart, subset, and integrand. -/
theorem original_window_chart_mass_le {a b : ℝ} (hbh : b ≤ h)
    (htimes : ∀ o, (restrictFamily P.poleRows (Ioo a b) o).times = Ioo a b)
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (K : ConvergenceChart (fun o => restrictFamily P.poleRows (Ioo a b) (o.map σ))
      ((restrictCorrespondence (P := P.poleRows) P.comparison (Ioo a b)).reindex
        (Option.map σ)) ∅) :
    ∀ᶠ i in atTop, ∃ he : IsLocalDiffeomorph (𝓡 K.lim.dim) (𝓡 (K.chart i).dim) ∞ (K.toCarrier i),
      ∀ t ∈ K.lim.times, ∃ ht : t ∈ (K.chart i).times,
      ∀ (W : Opens K.lim.Carrier) [Nonempty W] [SigmaCompactSpace W] (B : Set W) (f : N → ℝ≥0∞),
        (∫⁻ x in B, f ((K.chart i).slice ⟨t, ht⟩ (K.toCarrier i x.val)).val
          ∂riemannianVolumeMeasure (𝓡 K.lim.dim) W
            ((localPullMetric ((K.chart i).metric t) (K.toCarrier i) he).restrictOpen W)) ≤
        ∫⁻ y, f y ∂riemannianVolumeMeasure 𝓘(ℝ, E) N (P.metric (σ i) t) := by
  classical
  have hdepth : Tendsto (fun i => (P.depth (σ i) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (P.depth_tendsto.comp hσ.tendsto_atTop)
  filter_upwards [K.eventually_embedding, hdepth.eventually (eventually_gt_atTop (-a))] with i he hd
  refine ⟨he.2.2, ?_⟩
  intro t hlim
  have hw : t ∈ Ioo a b := (htimes none).le (K.lim.times_subset hlim)
  let ht := he.1 hlim
  refine ⟨ht, ?_⟩
  intro W _ _ B f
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
  let e := K.toCarrier i ∘ (Subtype.val : W → K.lim.Carrier)
  have he' := isLocalDiffeomorph_comp he.2.2 (isLocalDiffeomorph_subtype_val W)
  have hi := closedStageChart_setLIntegral_eq hh (P.depth (σ i)) (P.metric (σ i))
    (P.ricciFlow (σ i)) (P.pole (σ i)) φ ⟨t, ht⟩ (hw.2.trans_le hbh)
    (by change -((P.depth (σ i) : ℝ) + 1) < t; linarith only [hd, hw.1])
    e he' (he.2.1.comp Subtype.val_injective) B f
  have hmetric : localPullMetric ((K.chart i).metric t) e he' =
      (localPullMetric ((K.chart i).metric t) (K.toCarrier i) he.2.2).restrictOpen W := by
    rw [← localPullMetric_subtype_val, localPullMetric_comp _ _ _ he.2.2 _ he']
  rw [← hmetric]
  exact hi.trans_le (setLIntegral_le_lintegral _ _)

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
