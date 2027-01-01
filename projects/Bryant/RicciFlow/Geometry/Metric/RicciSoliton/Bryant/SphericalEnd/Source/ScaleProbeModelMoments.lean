/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Polar integrals and orbit geometry for the distance observation

At backward time one the angular squared-distance expectations require
only the `sin θ` and `sin² θ` polar weights. The integrations and strict
gap below are independent of identifying a candidate flow's measured
slice with its canonical Gaussian/uniform product law.
-/
open Set Real MeasureTheory
open scoped BigOperators
namespace BryantBlueprint.SphericalEnd
noncomputable section

/-- Unnormalized second angular moment of the round two-sphere. -/
theorem polar_integral_angle_sq_sin :
    ∫ x in 0..π, x ^ 2 * sin x = π ^ 2 - 4 := by
  let F := fun x : ℝ => -(x ^ 2 * cos x) + 2 * (x * sin x) + 2 * cos x
  have hD (x : ℝ) : HasDerivAt F (x ^ 2 * sin x) x := by
    have hx := hasDerivAt_id x
    convert! (((((hx.pow 2).mul (hasDerivAt_cos x)).neg).add
      (((hasDerivAt_id x).mul (hasDerivAt_sin x)).const_mul 2)).add
      ((hasDerivAt_cos x).const_mul 2)) using 1
    simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hD x)
      (((continuous_id.pow 2).mul continuous_sin).intervalIntegrable 0 π)]
  simp [F]
  ring

/-- Unnormalized second angular moment of the round three-sphere. -/
theorem polar_integral_angle_sq_sin_sq :
    ∫ x in 0..π, x ^ 2 * sin x ^ 2 = π ^ 3 / 6 - π / 4 := by
  let F := fun x : ℝ => x ^ 3 / 6 - x ^ 2 * sin (2 * x) / 4 -
    x * cos (2 * x) / 4 + sin (2 * x) / 8
  have hD (x : ℝ) : HasDerivAt F (x ^ 2 * sin x ^ 2) x := by
    have hx := hasDerivAt_id x
    have h2 := hx.const_mul 2
    convert! (((((hx.pow 3).div_const 6).sub (((hx.pow 2).mul h2.sin).div_const 4)).sub
      ((hx.mul h2.cos).div_const 4)).add (h2.sin.div_const 8)) using 1
    simp [cos_two_mul_eq_one_sub]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hD x)
      (((continuous_id.pow 2).mul (continuous_sin.pow 2)).intervalIntegrable 0 π)]
  simp [F]

/-- Normalized squared-distance means of the polar angular laws including
the radii and independent Euclidean contributions of the two cylinders. -/
theorem normalized_cylindrical_polar_moments :
    2 * (∫ θ in 0..π, θ ^ 2 * sin θ) / (∫ θ in 0..π, sin θ) + 8 = π ^ 2 + 4 ∧
    4 * (∫ θ in 0..π, θ ^ 2 * sin θ ^ 2) / (∫ θ in 0..π, sin θ ^ 2) + 4 =
      4 * π ^ 2 / 3 + 2 := by
  rw [polar_integral_angle_sq_sin, polar_integral_angle_sq_sin_sq, integral_sin, integral_sin_sq]
  simp only [cos_zero, cos_pi, sin_zero, sin_pi, zero_mul, sub_zero,
    zero_add]
  constructor <;> field_simp [pi_pos.ne'] <;> ring

/-- A strict quantitative gap between the other nontrivial-quotient upper
bounds, the full cylindrical value, and the trivial flat value. -/
theorem spherical_probe_model_gap :
    π ^ 2 + 4 < 149 / 10 ∧ 16 - 4 / π < 149 / 10 ∧
    15 < 4 * π ^ 2 / 3 + 2 ∧ 4 * π ^ 2 / 3 + 2 < 153 / 10 ∧ (153 / 10 : ℝ) < 16 := by
  have h₁ := pi_gt_d2
  have h₂ := pi_lt_d2
  have hloe : (3.14 : ℝ) ^ 2 < π ^ 2 := by nlinarith [sq_nonneg (π - 3.14)]
  have hhi : π ^ 2 < (3.15 : ℝ) ^ 2 := by nlinarith [mul_pos (sub_pos.mpr h₂) pi_pos]
  refine ⟨by nlinarith, ?_, by nlinarith, by nlinarith, by norm_num⟩
  rw [sub_lt_comm, lt_div_iff₀ pi_pos]
  nlinarith

end
end BryantBlueprint.SphericalEnd
