/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.MeanValue

/-! # The actual solution of a constant bounded-operator evolution equation -/

noncomputable section
namespace ContinuousLinearMap
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
private local instance : NormedAlgebra ℚ (E →L[ℝ] E) := NormedAlgebra.restrictScalars ℚ ℝ _

/-- Any actual solution of the constant bounded-operator ODE is the operator
exponential applied to its initial value. Global uniqueness is proved by
differentiating an actual integrating factor, without a supplied flow law. -/
theorem eq_exp_smul_of_hasDerivAt (A : E →L[ℝ] E) (f : ℝ → E)
    (hf : ∀ t, HasDerivAt f (A (f t)) t) (t : ℝ) :
    f t = NormedSpace.exp (t • A) (f 0) := by
  let g (s : ℝ) := NormedSpace.exp (s • -A) (f s)
  have hg (s : ℝ) : HasDerivAt g 0 s := by
    convert (hasDerivAt_exp_smul_const (-A) s).clm_apply (hf s) using 1
    simp only [mul_apply_eq_comp, _root_.neg_apply, map_neg, neg_add_cancel]
  have hc := is_const_of_deriv_eq_zero (fun s => (hg s).differentiableAt)
    (fun s => (hg s).deriv) t 0
  have hinv : NormedSpace.exp (t • A) * NormedSpace.exp (t • -A) = 1 := by
    rw [smul_neg, ← NormedSpace.exp_add_of_commute (Commute.refl (t • A)).neg_right,
      add_neg_cancel, NormedSpace.exp_zero]
  have heq := congrArg (fun z => NormedSpace.exp (t • A) z) hc
  change NormedSpace.exp (t • A) (NormedSpace.exp (t • -A) (f t)) =
    NormedSpace.exp (t • A) (NormedSpace.exp ((0 : ℝ) • -A) (f 0)) at heq
  rw [zero_smul, NormedSpace.exp_zero, one_apply_eq_self] at heq
  change (NormedSpace.exp (t • A) * NormedSpace.exp (t • -A)) (f t) = _ at heq
  rwa [hinv, one_apply_eq_self] at heq

end ContinuousLinearMap
