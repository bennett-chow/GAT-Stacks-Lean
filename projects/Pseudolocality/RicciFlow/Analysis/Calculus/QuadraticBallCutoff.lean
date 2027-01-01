/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual

/-! # A quadratic cutoff for compact-ball comparison

The polynomial is used only on the closed ball. It vanishes on the sphere
and is bounded below on the half-ball; no global compact support is claimed.
-/
set_option autoImplicit false
noncomputable section
open Set Metric
open scoped ContDiff
namespace RicciFlow.Analysis.Calculus
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The quadratic cutoff, restricted to its ball in applications. -/
def quadraticBallCutoff (x₀ : E) (r : ℝ) (x : E) : ℝ :=
  1 - (r ^ 2)⁻¹ * ‖x - x₀‖ ^ 2

/-- The actual derivative of the quadratic ball cutoff. -/
theorem fderiv_quadraticBallCutoff (x₀ x : E) (r : ℝ) :
    fderiv ℝ (quadraticBallCutoff x₀ r) x =
      -(2 / r ^ 2) • innerSL ℝ (x - x₀) := by
  have hd : DifferentiableAt ℝ (fun y : E => ‖y - x₀‖ ^ 2) x := by
    exact (contDiff_norm_sq ℝ (n := 1)).differentiable (by norm_num) |>.differentiableAt.comp x
      (differentiableAt_id.sub_const x₀)
  unfold quadraticBallCutoff
  rw [fderiv_const_sub, fderiv_const_mul hd,
    fderiv_comp_sub (f := fun y : E => ‖y‖ ^ 2), fderiv_norm_sq_apply]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, ← neg_smul]
  congr 1
  simp [div_eq_mul_inv, mul_comm]

/-- The actual Hessian is the constant negative scalar inner product. -/
theorem hessian_quadraticBallCutoff (x₀ x : E) (r : ℝ) :
    fderiv ℝ (fderiv ℝ (quadraticBallCutoff x₀ r)) x =
      -(2 / r ^ 2) • innerSL ℝ := by
  have he : fderiv ℝ (quadraticBallCutoff x₀ r) =
      fun y => -(2 / r ^ 2) • innerSL ℝ (y - x₀) := by
    funext y
    exact fderiv_quadraticBallCutoff x₀ y r
  have hd : DifferentiableAt ℝ (fun y : E => innerSL ℝ (y - x₀)) x :=
    (innerSL ℝ).differentiableAt.comp x (differentiableAt_id.sub_const x₀)
  rw [he, fderiv_fun_const_smul hd]
  rw [fderiv_comp_sub, ContinuousLinearMap.fderiv]

/-- Smoothness, boundary and interior values, and scaled first and second
actual derivative bounds for the same polynomial cutoff. -/
theorem quadraticBallCutoff_bounds (x₀ : E) {r : ℝ} (hr : 0 < r) :
    ContDiff ℝ ∞ (quadraticBallCutoff x₀ r) ∧
    (∀ x ∈ closedBall x₀ r, 0 ≤ quadraticBallCutoff x₀ r x ∧
      quadraticBallCutoff x₀ r x ≤ 1 ∧
      ‖fderiv ℝ (quadraticBallCutoff x₀ r) x‖ ≤ 2 / r) ∧
    (∀ x ∈ sphere x₀ r, quadraticBallCutoff x₀ r x = 0) ∧
    (∀ x ∈ closedBall x₀ (r / 2), (3 : ℝ) / 4 ≤ quadraticBallCutoff x₀ r x) ∧
    (∀ x, ‖fderiv ℝ (fderiv ℝ (quadraticBallCutoff x₀ r)) x‖ ≤ 2 / r ^ 2) := by
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  refine ⟨contDiff_const.sub (contDiff_const.mul
    ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const))), ?_, ?_, ?_, ?_⟩
  · intro x hx
    have hn : ‖x - x₀‖ ≤ r := by simpa [mem_closedBall, dist_eq_norm] using hx
    have hs : ‖x - x₀‖ ^ 2 ≤ r ^ 2 := (sq_le_sq₀ (norm_nonneg _) hr.le).2 hn
    refine ⟨?_, ?_, ?_⟩
    · unfold quadraticBallCutoff
      have := (div_le_one hr2).2 hs
      simpa [div_eq_mul_inv, mul_comm] using sub_nonneg.mpr this
    · unfold quadraticBallCutoff
      exact sub_le_self _ (mul_nonneg (inv_nonneg.mpr hr2.le) (sq_nonneg _))
    · rw [fderiv_quadraticBallCutoff, norm_smul, Real.norm_eq_abs,
        abs_neg, abs_of_pos (div_pos (by norm_num) hr2), innerSL_apply_norm]
      calc
        _ ≤ (2 / r ^ 2) * r := mul_le_mul_of_nonneg_left hn (by positivity)
        _ = 2 / r := by field_simp
  · intro x hx
    have hn : ‖x - x₀‖ = r := by simpa [mem_sphere, dist_eq_norm] using hx
    simp [quadraticBallCutoff, hn, ne_of_gt hr2]
  · intro x hx
    have hn : ‖x - x₀‖ ≤ r / 2 := by simpa [mem_closedBall, dist_eq_norm] using hx
    have hs : ‖x - x₀‖ ^ 2 ≤ (r / 2) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 hn
    unfold quadraticBallCutoff
    have hd : ‖x - x₀‖ ^ 2 / r ^ 2 ≤ 1 / 4 := (div_le_iff₀ hr2).2 (by nlinarith)
    rw [mul_comm, ← div_eq_mul_inv]
    linarith
  · intro x
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro w
    rw [hessian_quadraticBallCutoff]
    simp only [_root_.smul_apply, smul_eq_mul, norm_mul, norm_neg]
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ 2 / r ^ 2)]
    calc
      _ ≤ (2 / r ^ 2) * (‖v‖ * ‖w‖) :=
        mul_le_mul_of_nonneg_left (norm_inner_le_norm v w) (by positivity)
      _ = _ := by ring

end RicciFlow.Analysis.Calculus
