/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue

/-! # A differentiable one-parameter group is its operator exponential

In a real Banach algebra, a multiplicative one-parameter family differentiable
at zero is the exponential of its tangent there. Global differentiability is
derived from the group law, not assumed. No commutativity of the algebra is used.
-/

noncomputable section
namespace NormedSpace
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
private local instance : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℝ _

omit [CompleteSpace A] in
/-- Differentiability at zero propagates along a multiplicative one-parameter family. -/
theorem hasDerivAt_of_oneParameter {f : ℝ → A} {B : A}
    (hmul : ∀ s t, f (s + t) = f s * f t) (hderiv : HasDerivAt f B 0) (t : ℝ) :
    HasDerivAt f (f t * B) t := by
  have hshift : HasDerivAt (fun s : ℝ => f (s - t)) B t := by
    simpa only [Function.comp_def, id_eq, one_smul] using
      hderiv.scomp_of_eq t ((hasDerivAt_id t).sub_const t) (by simp)
  convert hshift.const_mul (f t) using 1
  ext s
  simpa only [← add_sub_assoc, add_sub_cancel_left] using hmul t (s - t)

/-- A multiplicative one-parameter family differentiable at zero is exactly the
convergent exponential of its tangent. -/
theorem oneParameter_eq_exp {f : ℝ → A} {B : A} (hzero : f 0 = 1)
    (hmul : ∀ s t, f (s + t) = f s * f t) (hderiv : HasDerivAt f B 0) (t : ℝ) :
    f t = exp (t • B) := by
  let g (s : ℝ) := f s * exp (s • -B)
  have hg (s : ℝ) : HasDerivAt g 0 s := by
    convert (hasDerivAt_of_oneParameter hmul hderiv s).mul
      (hasDerivAt_exp_smul_const' (-B) s) using 1
    simp only [mul_assoc, neg_mul, mul_neg, add_neg_cancel]
  have hc := is_const_of_deriv_eq_zero (fun s => (hg s).differentiableAt)
    (fun s => (hg s).deriv) t 0
  have hprod : f t * exp (t • -B) = 1 := by
    simpa only [g, zero_smul, exp_zero, hzero, one_mul] using hc
  have hinv : exp (t • -B) * exp (t • B) = 1 := by
    rw [smul_neg, ← exp_add_of_commute (Commute.refl (t • B)).neg_left,
      neg_add_cancel, exp_zero]
  calc
    f t = f t * (exp (t • -B) * exp (t • B)) := by rw [hinv, mul_one]
    _ = exp (t • B) := by rw [← mul_assoc, hprod, one_mul]
end NormedSpace
