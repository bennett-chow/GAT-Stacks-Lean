/-
Copyright (c) 2026 Ayush Khaitan. All rights reserved.
No license is granted by this file.
Authors: Ayush Khaitan (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.SupportFutureCompletion
import RicciFlow.Bamler.MetricFlow.CompletionExistence

/-!
# Future completion with the actual support flow

This consumer combines the existing completion-existence theorem with the
support adapter. The supplied empty-new-slice property discharges the adapter's
premise. The result works on arbitrary time subsets, keeps the same concentration
constant and identifies the second completed flow with the actual support of
the first. The adapter separately exposes the original embedding's point map.
-/

open Set
open scoped NNReal

universe u

namespace Bamler.MetricFlow

/-- Every concentrated metric flow has a future completion whose actual support
flow completes the original support flow, with the same concentration constant
in both constructions. No interval or nonempty-future assumption is added. -/
theorem exists_futureCompletion_with_supportFlow {I : Set ℝ}
    (F : MetricFlow.{u} I) {H : ℝ≥0} (hF : F.IsHConcentrated H) :
    ∃ (C : FutureCompletion F) (D : FutureCompletion F.supportFlow),
      C.concentrationConstant = H ∧ D.flow = C.flow.supportFlow ∧
        D.concentrationConstant = H := by
  obtain ⟨C, hH, hE⟩ := F.exists_futureCompletion hF
  exact ⟨C, C.supportFlowOfEmptyNewSlices hE, hH, rfl, hH⟩

end Bamler.MetricFlow
