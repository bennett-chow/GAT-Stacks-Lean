/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # Comparing a real power with a larger natural power at a chosen scale -/

set_option autoImplicit false
namespace Real

/-- A nonnegative real power is controlled by a larger natural power after
normalization at any positive scale. Zero bases and zero exponents are included. -/
theorem rpow_le_scale_mul_one_add_pow_div {a r q : ℝ} {m : ℕ}
    (ha : 0 ≤ a) (hr : 0 < r) (hq : 0 ≤ q) (hqm : q ≤ m) :
    a ^ q ≤ r ^ q * (1 + (a / r) ^ m) := by
  have hx : 0 ≤ a / r := div_nonneg ha hr.le
  have hb : (a / r) ^ q ≤ 1 + (a / r) ^ m := by
    by_cases hsmall : a / r ≤ 1
    · exact (rpow_le_one hx hsmall hq).trans (le_add_of_nonneg_right (pow_nonneg hx _))
    · have hh := rpow_le_rpow_of_exponent_le (le_of_not_ge hsmall) hqm
      rw [rpow_natCast] at hh
      linarith only [hh]
  calc
    a ^ q = r ^ q * (a / r) ^ q := by
      rw [← mul_rpow hr.le hx, mul_div_cancel₀ _ hr.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left hb (rpow_nonneg hr.le _)

end Real
