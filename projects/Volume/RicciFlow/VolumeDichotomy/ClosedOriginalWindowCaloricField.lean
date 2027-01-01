/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedActualSliceHeatChart
import RicciFlow.VolumeDichotomy.ClosedTimeIndependentHeatPullback
import RicciFlow.VolumeDichotomy.ClosedOriginalAtlasWindow
import RicciFlow.Bamler.MetricFlow.RegularChartTimeLift
import RicciFlow.Bamler.MetricFlow.ConvergenceChart
import DifferentialGeometry.Geometry.Metric.Pullback.LocalComposition
import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.Open

/-! # Pullback of actual closed caloric fields to every member of the original atlas -/

noncomputable section
open Set Filter TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.Geometry.Curvature
open RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- Physical heat reproduction on the closed flow supplies the joint smoothness
and heat equation of the stage coordinate on the entire comparison member. -/
theorem original_window_caloric_on_chart {a b : ℝ}
    (htimes : ∀ o, (restrictFamily P.poleRows (Ioo a b) o).times = Ioo a b)
    (σ : ℕ → ℕ)
    (K : ConvergenceChart (fun o => restrictFamily P.poleRows (Ioo a b) (o.map σ))
      ((restrictCorrespondence (P := P.poleRows) P.comparison (Ioo a b)).reindex
        (Option.map σ)) ∅) :
    ∀ᶠ i in atTop, ∃ he : IsLocalDiffeomorph (𝓡 K.lim.dim) (𝓡 (K.chart i).dim) ∞ (K.toCarrier i),
      ∀ (l r : ℝ) (hle : l ≤ r), Ioo l r ⊆ K.lim.times →
      ∀ f : ℝ → N → ℝ, IsHeatOn (RealTimeInterval.closed l r hle)
        (leviCivitaFamily (P.metric (σ i))) f →
      ∀ c ∈ Ioo l r, ∀ d ∈ Ioo l r, ∀ hcd : c ≤ d,
        IsHeatOn (RealTimeInterval.closed c d hcd)
          (leviCivitaFamily fun t => localPullMetric ((K.chart i).metric t) (K.toCarrier i) he)
          (fun t x => pullFun (K.chart i) (K.toCarrier i) (fun z => f z.time z.point.val)
            (t, x)) := by
  classical
  filter_upwards [K.eventually_embedding] with i hi
  refine ⟨hi.2.2, ?_⟩
  intro l r hle hsub f hf c hc d hd hcd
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
  have hu := closedActualSlice_heat_pullback_on_chart hh (P.depth (σ i)) (P.metric (σ i))
    (P.ricciFlow (σ i)) (P.pole (σ i)) φ hle (hsub.trans hi.1) f hf c hc d hd hcd
  exact closedLine_heat_pullback_on_slab (RealTimeInterval.closed c d hcd)
    (fun t => localPullMetric (φ.metric t) (K.toCarrier i) hi.2.2) φ.metric (K.toCarrier i) hi.2.2
    (fun t _ x v w => (localPullMetric_inner _ _ _ x v w).symm) _ hu

/-- The actual stage scalar, including a signed strong splitting coordinate,
solves the heat equation for the pulled metric on each open spatial subdomain.
All domains, physical interior subbands, and tests share the row threshold. -/
theorem original_window_caloric_pullback {a b : ℝ}
    (htimes : ∀ o, (restrictFamily P.poleRows (Ioo a b) o).times = Ioo a b)
    (σ : ℕ → ℕ)
    (K : ConvergenceChart (fun o => restrictFamily P.poleRows (Ioo a b) (o.map σ))
      ((restrictCorrespondence (P := P.poleRows) P.comparison (Ioo a b)).reindex
        (Option.map σ)) ∅) :
    ∀ᶠ i in atTop, ∃ he : IsLocalDiffeomorph (𝓡 K.lim.dim) (𝓡 (K.chart i).dim) ∞ (K.toCarrier i),
      ∀ (W : Opens K.lim.Carrier) (l r : ℝ) (hle : l ≤ r), Ioo l r ⊆ K.lim.times →
      ∀ f : ℝ → N → ℝ, IsHeatOn (RealTimeInterval.closed l r hle)
        (leviCivitaFamily (P.metric (σ i))) f →
      ∀ c ∈ Ioo l r, ∀ d ∈ Ioo l r, ∀ hcd : c ≤ d,
        IsHeatOn (RealTimeInterval.closed c d hcd)
          (leviCivitaFamily fun t => (localPullMetric ((K.chart i).metric t)
            (K.toCarrier i) he).restrictOpen W)
          (fun t x => pullFun (K.chart i) (K.toCarrier i) (fun z => f z.time z.point.val)
            (t, (x : K.lim.Carrier))) := by
  classical
  filter_upwards [P.original_window_caloric_on_chart htimes σ K] with i hi
  obtain ⟨he, hstage⟩ := hi
  refine ⟨he, ?_⟩
  intro W l r hle hsub f hf c hc d hd hcd
  let G (t : ℝ) := localPullMetric ((K.chart i).metric t) (K.toCarrier i) he
  exact closedLine_heat_pullback_on_slab (RealTimeInterval.closed c d hcd)
    (fun t => (G t).restrictOpen W) G (Subtype.val : W → K.lim.Carrier)
    (isLocalDiffeomorph_subtype_val W)
    (fun t _ x v w => by
      rw [← localPullMetric_subtype_val (G t) W, localPullMetric_inner (G t)])
    _ (hstage l r hle hsub f hf c hc d hd hcd)

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
