/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentStageTerminalKernel
import RicciFlow.VolumeDichotomy.ClosedPresentationPoleRows
import RicciFlow.Bamler.MetricFlow.PairVaryingConullLimit

/-! # The full pole presentation on the original closed-flow comparison maps -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Function MeasureTheory DifferentialGeometry
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open scoped Manifold ContDiff Topology ENNReal NNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {S R : MetricFlowPair.{u} (Iic h)}

/-- Transport the limit embedding through the given isometry, keeping the
original ambient, closed rows, embeddings, and Nash entropy floor. -/
def on_prescribed_pair_isometry (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L S)
    (e : AEIsometry S R) : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L R where
  depth := P.depth
  depth_tendsto := P.depth_tendsto
  metric := P.metric
  ricciFlow := P.ricciFlow
  pole := P.pole
  comparison := MetricFlowPair.transportLimit (P := P.poleRows) P.comparison e
  converges := P.converges.transportLimit e (empty_subset _)
  entropy := P.entropy

/-- The one-point extension of an original based tangent stage has a closed
presentation using the same comparison spaces and source embeddings. Every
kernel comparison cost through two negative times is preserved exactly. -/
theorem exists_filled_tangent_stage_on_prescribed_comparison
    (G : MetricFlow.{u} (Iic (0 : ℝ))) (z : G.Slice ⟨0, by simp⟩)
    (c : ℝ≥0) [NeZero c] {H : ℝ≥0} (conc : G.IsHConcentrated H)
    (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N)
      (le_refl 0) L (closedTangentSourcePair G z c)) :
    ∃ R : MetricFlowPair.{u} (Iic (0 : ℝ)), R.times = Iic 0 ∧ R.HasSingletonSlice 0 ∧
      R.flow.IsHConcentrated H ∧ ∃ e : AEIsometry (closedTangentSourcePair G z c) R,
        e.times = Iio 0 ∧
        let U := P.on_prescribed_pair_isometry e
        U.depth = P.depth ∧ U.metric = P.metric ∧ U.pole = P.pole ∧
        (∀ n, U.comparison.times (some n) = P.comparison.times (some n)) ∧
        ∀ (n : ℕ) (s t : U.comparison.commonTimes (some n) none) (hst : s ≤ t)
          (x : (P.poleRows (some n)).flow.Slice ⟨t, P.comparison.subset_domain (some n) t.2.1⟩)
          (y : (closedTangentSourcePair G z c).flow.Slice ⟨t, e.subset_left t.2.2.2⟩),
          U.comparison.kernelTransportCost (some n) none s t hst (x, e.iso.slice ⟨t, t.2.2.2⟩ y) =
            P.comparison.kernelTransportCost (some n) none ⟨s, s.2.1, s.2.2.1⟩
              ⟨t, t.2.1, t.2.2.1⟩ hst (x, y) := by
  obtain ⟨R, full, pole, concR, e, past⟩ :=
    exists_concentrated_tangent_stage_with_original_past G z c conc
  exact ⟨R, full, pole, concR, e, past, rfl, rfl, rfl, fun _ => rfl,
    transportLimit_kernelTransportCost (P := P.poleRows) P.comparison e⟩

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
