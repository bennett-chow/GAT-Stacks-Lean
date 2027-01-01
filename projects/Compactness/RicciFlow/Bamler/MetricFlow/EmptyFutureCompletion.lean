/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.EmptyTimeExtension
import RicciFlow.Bamler.MetricFlow.FutureCompletion
/-! # Future completion when every added time has an empty old future
This is a conditional case of journal Theorem 4.16. Earlier nonempty old slices
are allowed and are preserved by the actual flow isometric embedding.
-/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal
universe u
namespace Bamler.MetricFlow
/-- If every new right-limit time has only empty strictly future old slices, an
actual future completion exists with exactly the original H and empty new slices.
All old slices and kernels, including earlier nonempty slices, are preserved. -/
theorem exists_futureCompletion_of_empty_future
    {I : Set ℝ} (F : MetricFlow.{u} I) {H : ℝ≥0} (hF : F.IsHConcentrated H)
    (hEmpty : ∀ s ∈ rightLimitClosure I \ I, ∀ t : I,
      s < (t : ℝ) → IsEmpty (F.Slice t)) :
    ∃ C : FutureCompletion F, C.concentrationConstant = H ∧
      ∀ t : rightLimitClosure I, (t : ℝ) ∉ I → IsEmpty (C.flow.Slice t) := by
  obtain ⟨G, hG, ⟨e⟩, hnew⟩ :=
    F.exists_extend_by_empty_slices hF (subset_rightLimitClosure I) hEmpty
  let C : FutureCompletion F :=
    { flow := G
      embedding := e
      futureContinuous := fun t ht => ((hnew t ht).2.1).future G t
      concentrationConstant := H
      concentrated := hG
      fullSupport := fun t ht => (hnew t ht).2.2 }
  exact ⟨C, rfl, fun t ht => (hnew t ht).1⟩
end Bamler.MetricFlow
