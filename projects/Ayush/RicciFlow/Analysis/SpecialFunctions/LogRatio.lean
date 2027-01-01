/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Logarithms of ratios of negative reals

For negative times `s ≤ t < 0`, the logarithmic elapsed time `log (s / t)` is nonnegative, vanishes
exactly at equal times, and realizes every nonnegative value.
-/

open Real

namespace Real

/-- For `s ≤ t < 0`, the ratio `s / t` is at least one, so its logarithm is nonnegative. -/
theorem log_div_nonneg_of_le_of_neg {s t : ℝ} (hst : s ≤ t) (ht : t < 0) : 0 ≤ log (s / t) :=
  log_nonneg ((one_le_div_of_neg ht).mpr hst)

/-- For negative `s, t`, the logarithm of `s / t` vanishes exactly when `s = t`. -/
theorem log_div_eq_zero_iff_of_neg {s t : ℝ} (hs : s < 0) (ht : t < 0) :
    log (s / t) = 0 ↔ s = t := by
  constructor
  · intro h
    have hpos : 0 < s / t := div_pos_of_neg_of_neg hs ht
    have h1 : s / t = 1 := by
      rcases log_eq_zero.mp h with h0 | h1 | hm
      · exact absurd h0 hpos.ne'
      · exact h1
      · linarith
    exact (div_eq_one_iff_eq ht.ne).mp h1
  · rintro rfl
    rw [div_self ht.ne, log_one]

/-- The elapsed time from `s` to `s e^{-σ}` is `σ`. -/
theorem log_div_mul_exp_neg {s : ℝ} (hs : s ≠ 0) (σ : ℝ) : log (s / (s * exp (-σ))) = σ := by
  rw [div_mul_cancel_left₀ hs, log_inv, log_exp, neg_neg]

end Real
