/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-! # Exponential defects in closed invariant subspaces

If an operator preserves a closed subspace and sends a vector into it, its
convergent exponential fixes that vector modulo the subspace. The proof uses
the actual convergent exponential series and its tail.
-/

namespace ContinuousLinearMap
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- An operator exponential is identity modulo a closed invariant subspace on
every vector whose image under the operator belongs to that subspace. -/
theorem exp_apply_sub_mem (A : E →L[ℝ] E) (W : Submodule ℝ E)
    (hW : IsClosed (W : Set E)) (hA : ∀ x ∈ W, A x ∈ W) {x : E} (hx : A x ∈ W) :
    NormedSpace.exp A x - x ∈ W := by
  have hp (n : ℕ) : (A ^ (n + 1)) x ∈ W := by
    induction n with
    | zero => simpa only [zero_add, pow_one] using hx
    | succ n ih =>
      simpa only [pow_succ', mul_apply_eq_comp] using hA _ ih
  have hs := (ContinuousLinearMap.apply ℝ E x).hasSum
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) A)
  have ht := (hasSum_nat_add_iff' (f := fun n => (ContinuousLinearMap.apply ℝ E x)
    ((n.factorial : ℝ)⁻¹ • A ^ n)) 1).mpr hs
  simp only [Finset.sum_range_one, Nat.factorial_zero, Nat.cast_one, inv_one,
    one_smul, pow_zero, apply_apply] at ht
  apply hW.mem_of_tendsto ht.tendsto_sum_nat
  apply Filter.Eventually.of_forall
  intro n
  apply W.sum_mem
  intro j _
  exact W.smul_mem _ (hp j)

end ContinuousLinearMap
