/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

/-! # Absorbing the ball-radius loss in a Gaussian exponent -/
noncomputable section
namespace RicciFlow.Analysis.Parabolic

/-- Positive-part ball separation retains half the squared center distance,
with exactly the squared total-radius error. -/
theorem positive_part_separation_sq_lower {d R : ℝ} (hd : 0 ≤ d) (hR : 0 ≤ R) :
    d ^ 2 / 2 - R ^ 2 ≤ max (d - R) 0 ^ 2 := by
  have hδ : 0 ≤ max (d - R) 0 := le_max_right _ _
  have hsum : d ≤ max (d - R) 0 + R := by linarith [le_max_left (d - R) 0]
  have hs := (sq_le_sq₀ hd (add_nonneg hδ hR)).mpr hsum
  nlinarith [sq_nonneg (max (d - R) 0 - R)]

/-- If the two mean-value windows fit with a positive gap, the radius loss
in their separation is absorbed by a universal one-half in the exponent.
No lower distance or noncollapsing assumption is used. -/
theorem ball_separation_gaussian_exponent_le
    {d r Λ T θ : ℝ} (hd : 0 ≤ d) (hr : 0 ≤ r) (hΛ : 1 ≤ Λ) (hT : 8 * r ^ 2 < T) :
    θ * T / 2 - max (d - 4 * r) 0 ^ 2 / (4 * Λ * T) ≤
      θ * T / 2 + (1 / 2 : ℝ) - d ^ 2 / (8 * Λ * T) := by
  have hT0 : 0 < T := lt_of_le_of_lt (by positivity) hT
  have hΛ0 : 0 < Λ := lt_of_lt_of_le zero_lt_one hΛ
  have hden : 0 < 4 * Λ * T := by positivity
  have hs := positive_part_separation_sq_lower hd (by positivity : 0 ≤ 4 * r)
  have hprod : T ≤ Λ * T := by nlinarith [mul_nonneg (sub_nonneg.mpr hΛ) hT0.le]
  have hnum : d ^ 2 / 2 - max (d - 4 * r) 0 ^ 2 ≤ (1 / 2 : ℝ) * (4 * Λ * T) := by
    nlinarith
  have hh := (div_le_iff₀ hden).mpr hnum
  have he : (d ^ 2 / 2 - max (d - 4 * r) 0 ^ 2) / (4 * Λ * T) =
      d ^ 2 / (8 * Λ * T) - max (d - 4 * r) 0 ^ 2 / (4 * Λ * T) := by
    field_simp
    ring
  rw [he] at hh
  linarith

end RicciFlow.Analysis.Parabolic
