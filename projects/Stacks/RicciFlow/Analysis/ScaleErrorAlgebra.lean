/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # From the expanded scale identity to the weighted error form

At a fixed scale `T`, write `P, E, H, F` for Gaussian integrals and `Q` for the term that
satisfies the signed bound `Q ≤ -d P + E`. Suppose the scale derivative `G` satisfies the
expanded identity `(1 - 1/T) T² G = Q + (2H - F)/T - H/T²`. For `T ≥ 2` and nonnegative data,
`G ≤ -d P/T² + 2E/T² + 4H/T³`, which is the input form `e - d·P/T²` with
`e = 2E/T² + 4H/T³` used by the weighted error consumer.

After multiplying the target by the positive factor `(1 - 1/T) T²` and substituting the bound
for `Q`, the difference is `dP/T + (1 - 2/T)(E + 2H/T) + F/T + H/T²`, which is nonnegative
for `T ≥ 2`. The statement is about real numbers; the identity and the signed bound are inputs.
-/

namespace RicciFlow.Analysis

/-- The expanded scale identity with the signed bound gives the weighted error form for
`T ≥ 2`. -/
theorem le_scale_errors_of_expanded {T d P E H F Q G : ℝ}
    (hT : 2 ≤ T) (hd : 0 ≤ d) (hP : 0 ≤ P) (hE : 0 ≤ E) (hH : 0 ≤ H) (hF : 0 ≤ F)
    (hQ : Q ≤ -d * P + E)
    (hG : (1 - 1 / T) * T ^ 2 * G = Q + (2 * H - F) / T - H / T ^ 2) :
    G ≤ -d * P / T ^ 2 + 2 * E / T ^ 2 + 4 * H / T ^ 3 := by
  have hT0 : 0 < T := by linarith
  -- `(1 - 1/T) T² = T (T - 1)` and `T - 1 > 0`.
  have hfac : (1 - 1 / T) * T ^ 2 = T * (T - 1) := by field_simp
  have hk : 0 < T * (T - 1) := mul_pos hT0 (by linarith)
  rw [hfac] at hG
  rw [← mul_le_mul_iff_of_pos_left hk, hG]
  -- The difference, cleared of denominators by `T³`.
  have hdiff : 0 ≤ d * P * T ^ 2 + (T - 2) * (E * T ^ 2 + 2 * H * T) + F * T ^ 2 + H * T := by
    have : 0 ≤ T - 2 := by linarith
    positivity
  have key : T * (T - 1) * (-d * P / T ^ 2 + 2 * E / T ^ 2 + 4 * H / T ^ 3)
      - (-d * P + E + (2 * H - F) / T - H / T ^ 2)
      = (d * P * T ^ 2 + (T - 2) * (E * T ^ 2 + 2 * H * T) + F * T ^ 2 + H * T) / T ^ 3 := by
    field_simp
    ring
  have : 0 ≤ T * (T - 1) * (-d * P / T ^ 2 + 2 * E / T ^ 2 + 4 * H / T ^ 3)
      - (-d * P + E + (2 * H - F) / T - H / T ^ 2) := by
    rw [key]; positivity
  linarith

end RicciFlow.Analysis
