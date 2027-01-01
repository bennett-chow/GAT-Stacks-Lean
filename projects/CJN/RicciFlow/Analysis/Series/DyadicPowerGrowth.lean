/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! A discrete multiplicative error gives polynomial growth in the scale ratio. -/

namespace Real

/-- A discrete multiplicative error gives polynomial growth in a scale ratio.
The exponent is explicitly linear in the one-step error. -/
theorem pow_succ_le_rpow_of_pow_le {b x a : ℝ} (hb : 1 < b) (hx : 0 < x)
    (ha : 0 ≤ a) (N : ℕ) (hscale : b ^ N ≤ x) :
    (1 + a) ^ (N + 1) ≤ (1 + a) * x ^ (a / Real.log b) := by
  have hlog : 0 < Real.log b := Real.log_pos hb
  have hnlog : (N : ℝ) * Real.log b ≤ Real.log x :=
    Real.le_log_of_pow_le (by linarith) hscale
  have herror : Real.log (1 + a) ≤ a := by
    simpa using Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + a)
  have hpow : (1 + a) ^ N ≤ x ^ (a / Real.log b) := by
    apply Real.rpow_le_of_le_log hx
    rw [Real.log_pow]
    calc
      _ ≤ (N : ℝ) * a := mul_le_mul_of_nonneg_left herror (Nat.cast_nonneg N)
      _ = (a / Real.log b) * ((N : ℝ) * Real.log b) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hnlog (div_nonneg ha hlog.le)
  simpa only [pow_succ, mul_comm (1 + a)] using
    mul_le_mul_of_nonneg_left hpow (by linarith : 0 ≤ 1 + a)

end Real
