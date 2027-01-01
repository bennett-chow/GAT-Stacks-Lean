/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.LocalCylinder.ParabolicDepth
import Mathlib.Analysis.Calculus.MeanValue

/-! # Depth maxima and the spatial lower bound supplied by a gradient estimate -/
set_option autoImplicit false
noncomputable section
open Set Metric
namespace RicciFlow.Analysis.Parabolic.LocalCylinder
variable {E : Type*} [NormedAddCommGroup E]

/-- At a maximum of actual depth^n times a nonnegative function, its value
on the depth/4 comparison cylinder is at most 2^n times its central value. -/
theorem depth_maximum_comparison_bound
    {x₀ x y : E} {R a b t s : ℝ} (n : ℕ) (u : ℝ → E → ℝ)
    (ht : t ∈ Icc a b) (hd : 0 < parabolicDepth x₀ R a t x)
    (hu : ∀ v ∈ Icc a b, ∀ z ∈ closedBall x₀ R, 0 ≤ u v z)
    (hmax : ∀ v ∈ Icc a b, ∀ z ∈ closedBall x₀ R,
      parabolicDepth x₀ R a v z ^ n * u v z ≤
        parabolicDepth x₀ R a t x ^ n * u t x)
    (hs : s ∈ Icc (t - (parabolicDepth x₀ R a t x / 4) ^ 2) t)
    (hy : y ∈ closedBall x (parabolicDepth x₀ R a t x / 4)) :
    u s y ≤ 2 ^ n * u t x := by
  obtain ⟨hs', hy', hdepth⟩ := parabolicDepth_comparison_cylinder ht hd hs hy
  have hsc : s ∈ Icc a b := ⟨hs'.1.le, hs'.2⟩
  have hyc := ball_subset_closedBall hy'
  have hu0 := hu s hsc y hyc
  have hp := pow_le_pow_left₀ (show 0 ≤ parabolicDepth x₀ R a t x / 2 by positivity)
    hdepth n
  have hm := (mul_le_mul_of_nonneg_right hp hu0).trans (hmax s hsc y hyc)
  have he : (parabolicDepth x₀ R a t x / 2) ^ n * (2 ^ n * u t x) =
      parabolicDepth x₀ R a t x ^ n * u t x := by
    rw [div_pow]
    field_simp
  rw [← he] at hm
  exact (mul_le_mul_iff_right₀ (pow_pos (show 0 < parabolicDepth x₀ R a t x / 2
    by positivity) n)).mp hm

variable [NormedSpace ℝ E]

/-- An actual derivative bound forces a positive function to retain half
its central value on a sufficiently small ball. -/
theorem half_value_on_ball_of_gradient_bound
    {f : E → ℝ} {x y : E} {r δ L : ℝ} (hr : 0 < r) (hδr : δ ≤ r)
    (hL : 0 ≤ L)
    (hf : ∀ z ∈ ball x r, DifferentiableAt ℝ f z)
    (hgrad : ∀ z ∈ ball x r, ‖fderiv ℝ f z‖ ≤ L)
    (hscale : L * δ ≤ f x / 2) (hy : y ∈ ball x δ) : f x / 2 ≤ f y := by
  have hx : x ∈ ball x r := mem_ball_self hr
  have hyr : y ∈ ball x r := (ball_subset_ball hδr) hy
  have h := (convex_ball x r).norm_image_sub_le_of_norm_fderiv_le hf hgrad hx hyr
  have hdist : ‖y - x‖ ≤ δ := by simpa [dist_eq_norm] using (mem_ball.mp hy).le
  have hm := mul_le_mul_of_nonneg_left hdist hL
  have ha := neg_le_abs (f y - f x)
  rw [Real.norm_eq_abs] at h
  linarith

end RicciFlow.Analysis.Parabolic.LocalCylinder
