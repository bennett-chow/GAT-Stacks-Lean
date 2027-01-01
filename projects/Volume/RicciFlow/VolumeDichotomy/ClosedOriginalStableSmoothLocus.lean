/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalSubsequenceSmoothLocus
import RicciFlow.VolumeDichotomy.ClosedStableSmoothComparison

/-! # One original presentation with a stable ancient smooth locus -/

noncomputable section
open Set Filter Function Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open Bamler.MetricFlow.SmoothConvergence
open DifferentialGeometry Bamler.SmoothFlow
open scoped Manifold ContDiff Topology NNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- One subsequence of the original closed metrics, poles, and comparison
has the same smooth locus as every further extraction of that presentation. -/
theorem exists_original_subsequence_with_stable_smooth_locus (full : Q.times = Iic h)
    (hH : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E))) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ κ : ℕ → ℕ, StrictMono κ →
      P.originalSelectedSmoothLocus full hH (σ ∘ κ) = P.originalSelectedSmoothLocus full hH σ := by
  let S := P.original_strict_past_setting full hH
  obtain ⟨σ, hσ, stable⟩ := closedSmoothSet_stable_on_one_subsequence P.originalOpenPairs
    P.originalOpenComparison S S.ordConnected_times (P.originalOpenPairs_nontrivial full)
    S.regularPartsCompatible' (fun z => by
      obtain ⟨s, hs, sh⟩ := exists_between (show (z.time : ℝ) < h from z.time.2.1)
      exact ⟨s, sh, hs⟩)
  exact ⟨σ, hσ, stable⟩

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
