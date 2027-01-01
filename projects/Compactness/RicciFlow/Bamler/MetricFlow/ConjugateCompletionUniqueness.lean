/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.CompletionUniqueness
/-! # Uniqueness of completion for flows carrying conjugate probabilities -/
open MeasureTheory ProbabilityTheory Set
universe u
namespace Bamler.MetricFlow.FutureCompletion
/-- A conjugate probability flow supplies the nonempty original future at every
new right limit. Its future completions are uniquely isometric relative to all
original points, without an additional nonemptiness or full-support hypothesis. -/
theorem existsUnique_flowIsometry_of_conjugateHeatFlow
    {I : Set ℝ} {F : MetricFlow.{u} I} (C D : FutureCompletion F)
    (μ : F.ConjugateHeatFlow) :
    ∃! ψ : FlowIsometry C.flow D.flow,
      ∀ (T : I) (w : F.Slice T),
        ψ.slice ⟨T, subset_rightLimitClosure I T.property⟩ (C.embedding.slice T w) =
          D.embedding.slice T w := by
  apply C.existsUnique_flowIsometry D
  intro t ht
  obtain ⟨T, hT, htT, _⟩ := mem_rightLimitClosure_iff.mp t.property 1 zero_lt_one
  exact ⟨⟨T, hT⟩, lt_of_le_of_ne htT (fun he => ht (he ▸ hT)),
    (μ.probability ⟨T, hT⟩).nonempty⟩
end Bamler.MetricFlow.FutureCompletion
