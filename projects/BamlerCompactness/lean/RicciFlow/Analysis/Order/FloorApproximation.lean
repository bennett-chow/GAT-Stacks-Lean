/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Quantization by natural-number floors
-/



universe u v

namespace Real
/-- Two nonnegative real numbers in the same floor bin of positive width
are closer than that width. -/
theorem abs_sub_lt_of_nat_floor_div_eq {x y δ : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hδ : 0 < δ) (h : ⌊x / δ⌋₊ = ⌊y / δ⌋₊) :
    |x - y| < δ := by
  have hxlo := Nat.floor_le (div_nonneg hx hδ.le)
  have hylo := Nat.floor_le (div_nonneg hy hδ.le)
  have hxhi := Nat.lt_floor_add_one (x / δ)
  have hyhi := Nat.lt_floor_add_one (y / δ)
  rw [← h] at hylo hyhi
  have hquot : |x / δ - y / δ| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  rw [← sub_div, abs_div, abs_of_pos hδ] at hquot
  simpa only [one_mul] using (div_lt_iff₀ hδ).mp hquot
end Real
