/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Tactic.Linarith

/-! # The quadratic error of a smooth cutoff -/

open Metric Set
open scoped ContDiff

namespace Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Subtract the tangent functional at x. A gradient Lipschitz
constant bounds the remaining error by a constant times the square
of the distance. This estimate needs no restriction on the center. -/
theorem exists_quadratic_support {f : E → ℝ} (hf : ContDiff ℝ ∞ f)
    (compact : HasCompactSupport f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E, ∃ A : E →L[ℝ] ℝ,
      ∀ y, f x + A (y - x) - C * ‖y - x‖ ^ 2 ≤ f y := by
  have diff : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  obtain ⟨C, lip⟩ := diff.lipschitzWith_of_hasCompactSupport (compact.fderiv ℝ) (by simp)
  refine ⟨C, C.coe_nonneg, fun x => ⟨fderiv ℝ f x, fun y => ?_⟩⟩
  have bound (z : E) (hz : z ∈ closedBall x ‖y - x‖) :
      ‖fderiv ℝ f z - fderiv ℝ f x‖ ≤ C * ‖y - x‖ := by
    rw [← dist_eq_norm]
    exact (lip.dist_le_mul z x).trans
      (mul_le_mul_of_nonneg_left (mem_closedBall.mp hz) C.coe_nonneg)
  have hy : y ∈ closedBall x ‖y - x‖ := by rw [mem_closedBall, dist_eq_norm]
  have est := (convex_closedBall x ‖y - x‖).norm_image_sub_le_of_norm_fderiv_le'
    (fun z _ => hf.differentiable (by simp) z) bound (mem_closedBall_self (norm_nonneg _)) hy
  rw [Real.norm_eq_abs, mul_assoc, ← sq] at est
  linarith [(abs_le.mp est).1]

/-- Twice a cutoff minus one puts the two plateaus at +1 and -1.
The lower quadratic support is multiplied by two. -/
theorem cutoff_support {f : E → ℝ} (hf : ContDiff ℝ ∞ f)
    (compact : HasCompactSupport f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E, ∃ A : E →L[ℝ] ℝ,
      ∀ y, (2 * f x - 1) + A (y - x) - C * ‖y - x‖ ^ 2 ≤ 2 * f y - 1 := by
  obtain ⟨C, hc, lower⟩ := exists_quadratic_support hf compact
  refine ⟨2 * C, mul_nonneg zero_le_two hc, fun x => ?_⟩
  obtain ⟨A, ha⟩ := lower x
  refine ⟨(2 : ℝ) • A, fun y => ?_⟩
  rw [smul_apply, smul_eq_mul]
  linarith [ha y]

end Real
