/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic.Linarith

/-! # An explicit lower clock at the singular initial time

Use the primitive of log with its continuous value at zero.
Its increment lies below the right endpoint rectangle on each
interval of the partition, including the first.
-/

namespace Real

variable {s t C a A : ℝ} {n : ℕ}

/-- The clock appropriate to a mass lower bound proportional to
the n-th power of the elapsed time, in real Ricci time. -/
noncomputable def lowerClock (n : ℕ) (C t : ℝ) : ℝ :=
  2 * n * (t * log t - t) - C * t

/-- The clock has value zero at zero. -/
theorem lowerClock_zero (n : ℕ) (C : ℝ) : lowerClock n C 0 = 0 := by
  simp [lowerClock]

/-- Continuity includes the singular endpoint. -/
theorem continuous_lowerClock (n : ℕ) (C : ℝ) : Continuous (lowerClock n C) :=
  (continuous_const.mul (continuous_mul_log.sub continuous_id)).sub
    (continuous_const.mul continuous_id)

/-- The primitive at the old node lies above the tangent at the
new node. No evaluation of the derivative at zero is used. -/
theorem lowerClock_increment (n : ℕ) (C : ℝ) (hs : 0 ≤ s) (st : s < t) :
    lowerClock n C t - lowerClock n C s ≤ (t - s) * (2 * n * log t - C) := by
  have ht := hs.trans_lt st
  have base : t * log t - t - (s * log s - s) ≤ (t - s) * log t := by
    rcases hs.eq_or_lt with h | h
    · subst s
      linarith
    have z := log_le_sub_one_of_pos (div_pos ht h)
    rw [log_div ht.ne' h.ne'] at z
    have q := (le_div_iff₀ h).mp (show log t - log s + 1 ≤ t / s by linarith)
    linarith
  unfold lowerClock
  linarith [mul_le_mul_of_nonneg_left base (show (0 : ℝ) ≤ 2 * n by positivity)]

/-- Choosing C to cover the affine slope and the logarithm of
the coefficient gives a subsolution density at every new node. -/
theorem lowerClock_density (hs : 0 ≤ s) (st : s < t) (ha : 0 < a)
    (cost : A ≤ C + 2 * log a) (n : ℕ) (v : ℝ) :
    exp (((v + t * A + lowerClock n C t) - (v + s * A + lowerClock n C s)) /
      (2 * (t - s))) ≤ a * t ^ n := by
  have ht := hs.trans_lt st
  have h := sub_pos.mpr st
  have eq : exp (log a + n * log t) = a * t ^ n := by
    rw [exp_add, exp_log ha, exp_nat_mul, exp_log ht]
  rw [← eq, exp_le_exp, div_le_iff₀ (by positivity : 0 < 2 * (t - s))]
  linarith [lowerClock_increment n C hs st, mul_le_mul_of_nonneg_left cost h.le]

end Real
