/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Oscillation about one decreases under smaller nonnegative powers. -/
namespace Real
/-- For a nonnegative base, the distance of its power from one is monotone in
the nonnegative exponent. The zero base and exponent are included. -/
theorem abs_rpow_sub_one_mono_exponent {x p q : ℝ} (hx : 0 ≤ x)
    (hp : 0 ≤ p) (hpq : p ≤ q) : |x ^ p - 1| ≤ |x ^ q - 1| := by
  rcases le_total x 1 with hx1 | hx1
  · have hxp := rpow_le_one hx hx1 hp
    have hxq := rpow_le_one hx hx1 (hp.trans hpq)
    have hqp := rpow_le_rpow_of_exponent_ge' hx hx1 hp hpq
    rw [abs_of_nonpos (sub_nonpos.mpr hxp), abs_of_nonpos (sub_nonpos.mpr hxq)]
    linarith only [hqp]
  · have hxp := one_le_rpow hx1 hp
    have hxq := one_le_rpow hx1 (hp.trans hpq)
    have hpq' := rpow_le_rpow_of_exponent_le hx1 hpq
    rw [abs_of_nonneg (sub_nonneg.mpr hxp), abs_of_nonneg (sub_nonneg.mpr hxq)]
    linarith only [hpq']
end Real
