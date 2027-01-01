/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.LogarithmicClock
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp

/-! # The logarithmic time correction for the continuous lower barrier -/

namespace Real

/-- The logarithm is differentiated only at positive elapsed times. -/
theorem hasDerivAt_lowerClock (n : ℕ) (C : ℝ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (lowerClock n C) (2 * n * log s - C) s := by
  simpa only [add_sub_cancel_right, mul_one] using!
    ((((hasDerivAt_mul_log hs.ne').sub (hasDerivAt_id' s)).const_mul (2 * n : ℝ)).sub
      ((hasDerivAt_id' s).const_mul C))

/-- Slope of the interpolation plus the continuous clock. -/
theorem hasDerivAt_static_gap {a b t u v p d C D : ℝ} (n : ℕ) (hat : a < t)
    {f : ℝ → ℝ} (hf : HasDerivAt f D t) :
    HasDerivAt (fun r => (1 - (r - a) / (b - a) - d) * u + (r - a) / (b - a) * v +
        d * p - f r + lowerClock n C (r - a))
      ((v - u) / (b - a) - D + (2 * n * log (t - a) - C)) t := by
  have diff := (hasDerivAt_id' t).sub_const a
  have hs := diff.div_const (b - a)
  have ht := (hasDerivAt_lowerClock n C (sub_pos.mpr hat)).comp t diff
  have lin := (((((hs.const_sub 1).sub_const d).mul_const u).add
    (hs.mul_const v)).add_const (d * p)).sub hf
  convert lin.add ht using 1
  · rfl
  · ring

/-- A single constant works down to arbitrarily small positive
starting times. The spare unit makes the comparison strict. -/
theorem static_gap_rate_neg (n : ℕ) {a b t m M u v D : ℝ}
    (ha : 0 < a) (hat : a < t) (ht : t ≤ b / 2) (hM : 0 ≤ M)
    (hu : |u| ≤ M) (hv : |v| ≤ M)
    (low : m + 2 * n * log ((t - a) / (b - a)) ≤ D) :
    (v - u) / (b - a) - D +
      (2 * n * log (t - a) - (4 * M / b + 2 * n * log b - m + 1)) < 0 := by
  have hb : 0 < b := by linarith
  have len : 0 < b - a := by linarith
  have slope : (v - u) / (b - a) ≤ 4 * M / b := by
    rw [div_le_div_iff₀ len hb]
    have hi := mul_le_mul_of_nonneg_right
      (show v - u ≤ 2 * M by linarith [abs_le.mp hu, abs_le.mp hv]) hb.le
    nlinarith [mul_le_mul_of_nonneg_left (show b / 2 ≤ b - a by linarith) hM]
  have hh := mul_le_mul_of_nonneg_left (Real.log_le_log len (show b - a ≤ b by linarith))
    (show 0 ≤ 2 * (n : ℝ) by positivity)
  rw [log_div (sub_pos.mpr hat).ne' len.ne'] at low
  linarith

end Real
