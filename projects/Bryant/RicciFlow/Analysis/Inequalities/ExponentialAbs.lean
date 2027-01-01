/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Exponential control of an absolute error from a lower bound -/

set_option autoImplicit false

namespace Real

/-- A one-sided lower bound gives exponential control of the distance
from any real anchor, with an explicit coefficient. -/
theorem abs_sub_le_mul_exp_of_lower_bound {x B α : ℝ}
    (hB : 0 ≤ B) (hα : 0 < α) (hx : -B ≤ x) (c : ℝ) :
    |x - c| ≤ (B + |c| + α⁻¹) * exp (α * B) * exp (α * x) := by
  have hy : 0 ≤ x + B := by linarith only [hx]
  have he := add_one_le_exp (α * (x + B))
  have he1 : 1 ≤ exp (α * (x + B)) := by
    linarith only [he, mul_nonneg hα.le hy]
  have hlin : x + B ≤ exp (α * (x + B)) / α :=
    (le_div_iff₀ hα).mpr (by nlinarith only [he])
  have habs : |x| ≤ x + 2 * B := abs_le.mpr
    ⟨by linarith only [hx], by linarith only [hB]⟩
  have hc := mul_le_mul_of_nonneg_left he1 (add_nonneg hB (abs_nonneg c))
  calc
    |x - c| ≤ |x| + |c| := abs_sub x c
    _ ≤ x + 2 * B + |c| := add_le_add habs le_rfl
    _ ≤ (B + |c| + α⁻¹) * exp (α * (x + B)) := by
      simp only [div_eq_mul_inv] at hlin
      nlinarith only [hlin, hc]
    _ = _ := by rw [mul_add, exp_add]; ring

end Real
