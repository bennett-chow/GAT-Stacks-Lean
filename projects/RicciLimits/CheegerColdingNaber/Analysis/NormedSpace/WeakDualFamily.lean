/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import Mathlib.Analysis.Normed.Module.WeakDual

/-! One weak-star subsequence for a countable bounded family of actual functionals. -/
noncomputable section
open Set Filter TopologicalSpace
open scoped Topology
namespace WeakDual

/-- A countable family of bounded sequences in the dual of a separable real
normed space has one subsequence converging at every coordinate and every test. -/
theorem exists_countable_family_subsequence
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [SeparableSpace E]
    {ι : Type*} [Countable ι] (f : ℕ → ι → StrongDual ℝ E) {C : ι → ℝ}
    (hf : ∀ i α, ‖f i α‖ ≤ C α) :
    ∃ (σ : ℕ → ℕ) (g : ι → StrongDual ℝ E), StrictMono σ ∧
      (∀ α, ‖g α‖ ≤ C α) ∧
      ∀ α x, Tendsto (fun i => f (σ i) α x) atTop (𝓝 (g α x)) := by
  let K (α : ι) : Set (WeakDual ℝ E) :=
    toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ E) (C α)
  have hK (α : ι) : IsCompact (K α) := isCompact_closedBall _ _
  let : ∀ α, CompactSpace (K α) := fun α => isCompact_iff_compactSpace.mp (hK α)
  let : ∀ α, MetrizableSpace (K α) := fun α => metrizable_of_isCompact ℝ E _ (hK α)
  let F (i : ℕ) (α : ι) : K α := ⟨(f i α).toWeakDual, by
    change (f i α : StrongDual ℝ E) ∈ Metric.closedBall (0 : StrongDual ℝ E) (C α)
    exact (mem_closedBall_zero_iff (E := StrongDual ℝ E)).mpr (hf i α)⟩
  obtain ⟨g, _, σ, hσ, hlim⟩ :=
    (isCompact_univ : IsCompact (univ : Set (∀ α, K α))).tendsto_subseq
      (fun i => mem_univ (F i))
  refine ⟨σ, fun α => (g α).val.toStrongDual, hσ, ?_, ?_⟩
  · intro α
    exact (mem_closedBall_zero_iff (E := StrongDual ℝ E)).mp (g α).property
  · intro α x
    have hα := tendsto_pi_nhds.mp hlim α
    have heval : Continuous (fun v : K α => (v : WeakDual ℝ E) x) :=
      (eval_continuous x).comp continuous_subtype_val
    exact (heval.tendsto (g α)).comp hα
end WeakDual
