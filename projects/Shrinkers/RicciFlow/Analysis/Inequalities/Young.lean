/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # A tunable absolute-value bound from a quadratic estimate -/

set_option autoImplicit false

namespace Real

/-- A quadratic Cauchy-Schwarz bound implies a Young bound with any
positive coefficient, including when either controlling energy is zero. -/
theorem abs_le_young_of_sq_le_mul {a u v b : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hb : 0 < b) (ha : a ^ 2 ≤ u * v) :
    |a| ≤ b * u + v / (4 * b) := by
  have hn : 0 ≤ b * u + v / (4 * b) := by positivity
  have hp : 4 * (b * u) * (v / (4 * b)) = u * v := by field_simp [hb.ne']
  have hs : a ^ 2 ≤ (b * u + v / (4 * b)) ^ 2 := by
    nlinarith only [ha, hp, sq_nonneg (b * u - v / (4 * b))]
  exact (sq_le_sq₀ (abs_nonneg a) hn).mp (by simpa only [sq_abs] using hs)

end Real
