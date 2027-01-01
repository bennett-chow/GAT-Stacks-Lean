/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.FlowIsometryExtension
import RicciFlow.Bamler.MetricFlow.FutureCompletion
/-! # Uniqueness of future completion with a nonempty original future -/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
universe u
namespace Bamler.MetricFlow.FutureCompletion
/-- Future completions are uniquely isometric relative to the original flow
when every new time has a nonempty original future slice. -/
theorem existsUnique_flowIsometry
    {I : Set ℝ} {F : MetricFlow.{u} I} (C D : FutureCompletion F)
    (hfuture : ∀ t : rightLimitClosure I, (t : ℝ) ∉ I →
      ∃ T : I, (t : ℝ) < T ∧ Nonempty (F.Slice T)) :
    ∃! ψ : FlowIsometry C.flow D.flow,
      ∀ (T : I) (w : F.Slice T),
        ψ.slice ⟨T, subset_rightLimitClosure I T.property⟩ (C.embedding.slice T w) =
          D.embedding.slice T w := by
  exact existsUnique_flowIsometryOver_of_futureContinuous F C.flow D.flow
    C.concentrated D.concentrated (subset_rightLimitClosure I) Subset.rfl Subset.rfl Subset.rfl
    C.embedding D.embedding C.futureContinuous D.futureContinuous C.fullSupport D.fullSupport
    hfuture
end Bamler.MetricFlow.FutureCompletion
