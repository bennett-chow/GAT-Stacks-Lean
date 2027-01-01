/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.SecondDerivativeProduct
import Mathlib.Analysis.InnerProductSpace.Dual

/-! # The actual derivative of squared gradient norm and its Hessian bound -/
set_option autoImplicit false
noncomputable section
namespace RicciFlow.Analysis.Calculus
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]

/-- The derivative of the actual squared dual norm is its basis contraction
with the actual Hessian. -/
theorem fderiv_gradient_norm_sq_apply (e : OrthonormalBasis ι ℝ E)
    {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x) (v : E) :
    fderiv ℝ (fun y => ‖fderiv ℝ f y‖ ^ 2) x v =
      2 * ∑ k, fderiv ℝ f x (e k) * fderiv ℝ (fderiv ℝ f) x v (e k) := by
  have hd (k : ι) : DifferentiableAt ℝ (fun y => fderiv ℝ f y (e k)) x :=
    ((hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt
      (by norm_num)
  have heq : (fun y => ‖fderiv ℝ f y‖ ^ 2) = (fun y => ∑ k, fderiv ℝ f y (e k) ^ 2) := by
    funext y
    exact e.norm_dual _
  rw [heq]
  simp only [pow_two]
  rw [fderiv_fun_sum (fun k _ => (hd k).fun_mul (hd k))]
  simp only [_root_.sum_apply]
  have hm (k : ι) := fderiv_fun_mul (hd k) (hd k)
  simp_rw [hm, _root_.add_apply, _root_.smul_apply, smul_eq_mul,
    fderiv_directional_apply hf]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  ring

/-- The actual squared-gradient energy has derivative bounded by four times
its value times the actual squared Hilbert-Schmidt Hessian norm. The estimate
remains valid when the gradient vanishes. -/
theorem norm_fderiv_gradient_norm_sq_sq_le (e : OrthonormalBasis ι ℝ E)
    {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x) :
    ‖fderiv ℝ (fun y => ‖fderiv ℝ f y‖ ^ 2) x‖ ^ 2 ≤
      4 * ‖fderiv ℝ f x‖ ^ 2 *
        (∑ i, ∑ j, fderiv ℝ (fderiv ℝ f) x (e i) (e j) ^ 2) := by
  rw [e.norm_dual]
  simp_rw [fderiv_gradient_norm_sq_apply e hf, mul_pow]
  have h (i : ι) := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun k => fderiv ℝ f x (e k)) (fun k => fderiv ℝ (fderiv ℝ f) x (e i) (e k))
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    mul_le_mul_of_nonneg_left (h i) (by norm_num : (0 : ℝ) ≤ 2 ^ 2))
  rw [← e.norm_dual] at hs
  calc
    _ ≤ ∑ i, 2 ^ 2 * (‖fderiv ℝ f x‖ ^ 2 *
        ∑ j, fderiv ℝ (fderiv ℝ f) x (e i) (e j) ^ 2) := hs
    _ = _ := by simp only [← Finset.mul_sum]; ring

end RicciFlow.Analysis.Calculus
