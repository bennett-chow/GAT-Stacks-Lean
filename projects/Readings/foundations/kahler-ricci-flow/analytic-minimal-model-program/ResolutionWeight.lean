/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Paying for a square in the moving volume

Split at the point where the log density reaches half of the
available exponential rate. The exponential integral in the fixed
volume pays for one side and a power of the density for the other.
-/

namespace Real

variable {a ε b z f : ℝ}

/-- Keep track of the loss from trading a square for an exponential. -/
theorem square_le_scaled_exp (hb : 0 < b) (hz : 0 ≤ z) :
    z ^ 2 ≤ (2 / b ^ 2) * exp (b * z) := by
  have h := pow_div_factorial_le_exp (b * z) (mul_nonneg hb.le hz) 2
  norm_num [Nat.factorial] at h
  calc
    z ^ 2 = 2 / b ^ 2 * ((b * z) ^ 2 / 2) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)

/-- A large density is harmless when its extra power pays for the
exponential. The small-density case uses the remaining half-rate. -/
theorem split_density_exp (hf : 0 < f) (hz : 0 ≤ z) (he : 0 < ε)
    (h₁ : b ≤ a / 2) (h₂ : b ≤ ε * (a / 2)) :
    f * exp (b * z) ≤ exp (a * z) + f ^ (1 + ε) := by
  rw [rpow_def_of_pos hf]
  conv_lhs => lhs; rw [← exp_log hf]
  rw [← exp_add]
  rcases le_total (log f) (a / 2 * z) with lo | hi
  · refine le_add_of_le_of_nonneg (exp_le_exp.mpr ?_) (exp_pos _).le
    linarith [mul_le_mul_of_nonneg_right h₁ hz]
  · refine le_add_of_nonneg_of_le (exp_pos _).le (exp_le_exp.mpr ?_)
    linarith [mul_le_mul_of_nonneg_right h₂ hz, mul_le_mul_of_nonneg_left hi he.le]

/-- The density may approach zero. No reciprocal of its minimum
appears in the estimate. -/
theorem weighted_square (ha : 0 < a) (he : 0 < ε) (hz : 0 ≤ z) (hf : 0 < f) :
    f * z ^ 2 ≤ (2 / min (a / 2) (ε * (a / 2)) ^ 2) *
      (exp (a * z) + f ^ (1 + ε)) := by
  let b := min (a / 2) (ε * (a / 2))
  have hb : 0 < b := lt_min (by positivity) (by positivity)
  calc
    f * z ^ 2 ≤ f * (2 / b ^ 2 * exp (b * z)) :=
      mul_le_mul_of_nonneg_left (square_le_scaled_exp hb hz) hf.le
    _ = 2 / b ^ 2 * (f * exp (b * z)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (split_density_exp hf hz he (min_le_left _ _) (min_le_right _ _)) (by positivity)

end Real
