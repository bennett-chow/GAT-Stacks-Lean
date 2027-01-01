/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedVaryingPoleRepresentative
import RicciFlow.VolumeDichotomy.ClosedWindowChartAtPositiveOriginalRadius

/-! # Finite-window comparison charts at prescribed positive-radius representatives -/
noncomputable section
open Set Filter DifferentialGeometry Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open Bamler.MetricFlow.SmoothConvergence Bamler.SmoothFlow
open scoped Manifold ContDiff Topology ENNReal NNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

set_option maxHeartbeats 1200000 in
-- The finite window may be specified before choosing its subsequence.
/-- At a point with a positive-radius representative, each prescribed interior
window admits a closed-source comparison chart through precisely that point. -/
theorem exists_finite_window_chart_of_original_radius_tail (full : Q.times = Iic h)
    (conc : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E))) (pole : Q.HasSingletonSlice h)
    (t : Q.times) (x : Q.flow.Slice t)
    (X : ∀ o, (P.poleRows o).flow.SpaceTime)
    (target : X none = (⟨t, x⟩ : Q.flow.SpaceTime))
    (conv : P.comparison.PointConvergesWithin (fun o => (X o).time) (fun o => (X o).point) ∅)
    {l : ℝ} (pos : 0 < l) (radius : ∀ᶠ i in atTop, ENNReal.ofReal l ≤
      P.rowCurvatureRadius i (X (some i)))
    {a b : ℝ} (inside : (t : ℝ) ∈ Ioo a b) (hb : b ≤ h) :
    ∃ (κ : ℕ → ℕ) (hκ : StrictMono κ),
      let D := P.subsequence κ hκ.tendsto_atTop
      (∀ o, (restrictFamily D.poleRows (Ioo a b) o).times = Ioo a b) ∧
      ∃ (σ : ℕ → ℕ) (_ : StrictMono σ)
        (K : ConvergenceChart (fun o => restrictFamily D.poleRows (Ioo a b) (o.map σ))
          ((restrictCorrespondence (P := D.poleRows) D.comparison (Ioo a b)).reindex
            (Option.map σ)) ∅) (y : K.lim.Carrier) (ht : (t : ℝ) ∈ interior K.lim.times),
        K.lim.slice ⟨t, interior_subset ht⟩ y = x := by
  obtain ⟨κ,hκ,setting,times⟩ := P.exists_original_open_window_setting full conc
    (inside.1.trans inside.2) hb
  let D := P.subsequence κ hκ.tendsto_atTop
  let rows i := closedPoleHeatPair hh (P.depth i) (P.metric i) (P.ricciFlow i) (P.pole i)
  obtain ⟨Y,same,selected,stage⟩ := original_selected_representative_on_varying_rows rows Q
    P.comparison κ hκ X conv
  have floor : ∀ᶠ i in atTop, ENNReal.ofReal l ≤ D.rowCurvatureRadius i (Y (some i)) := by
    filter_upwards [hκ.tendsto_atTop.eventually radius] with i hi
    exact hi.trans_eq ((congrArg (P.rowCurvatureRadius (κ i)) (stage i)).symm)
  refine ⟨κ,hκ,times,?_⟩
  exact D.exists_window_chart_at_positive_original_radius full conc pole hb setting times t
    inside x Y (same.trans target) selected pos floor

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
