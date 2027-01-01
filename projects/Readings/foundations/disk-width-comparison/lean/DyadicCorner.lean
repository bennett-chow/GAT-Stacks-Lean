/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The dyadic interval containing a corner

At level n the left endpoint index is the quotient in the division of 2^n by 3.
The remainder alternates between 1 and 2. This makes the slopes of the chords
of the absolute value graph alternate even as the interval shrinks.
-/

noncomputable section

namespace RicciFlow.Poincare.DyadicCorner

open Filter
open scoped Topology

def leftIndex (n : ℕ) : ℕ := 2 ^ n / 3

def left (n : ℕ) : ℝ := (leftIndex n : ℝ) / 2 ^ n

def right (n : ℕ) : ℝ := ((leftIndex n : ℝ) + 1) / 2 ^ n

def corner (x : ℝ) : ℝ := |x - 1 / 3|

-- BEGIN READER dyadic_remainder
/-- A third of the interval is to the left of the corner at even levels,
two thirds at odd levels. -/
theorem dyadic_remainder (n : ℕ) :
    2 ^ n = 3 * leftIndex n + (if Even n then 1 else 2) := by
  unfold leftIndex
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Nat.even_add_one, pow_succ]
    by_cases h : Even n
    · simp only [h, not_true_eq_false, ite_true, ite_false] at ih ⊢
      omega
    · simp only [h, not_false_eq_true, ite_true, ite_false] at ih ⊢
      omega
-- END READER dyadic_remainder

-- BEGIN READER corner_secant_eq
/-- These are the actual endpoints of a dyadic interval containing the corner.
The quotient of the changes in height and position is ±1/3. -/
theorem corner_secant_eq (n : ℕ) :
    left n < 1 / 3 ∧ (1 : ℝ) / 3 < right n ∧
      slope corner (left n) (right n) = (-1 : ℝ) ^ n / 3 := by
  have hpow : 0 < (2 : ℝ) ^ n := by positivity
  have hrem : (2 : ℝ) ^ n = 3 * (leftIndex n : ℝ) + (if Even n then 1 else 2) := by
    exact_mod_cast dyadic_remainder n
  -- The corner is strictly inside the selected interval at every level.
  have hl : left n < 1 / 3 := by
    rw [left, div_lt_div_iff₀ hpow (by norm_num)]
    split at hrem <;> linarith
  have hr : (1 : ℝ) / 3 < right n := by
    rw [right, div_lt_div_iff₀ (by norm_num) hpow]
    split at hrem <;> linarith
  refine ⟨hl, hr, ?_⟩
  rw [slope_def_field, corner, corner, abs_of_pos (sub_pos.mpr hr),
    abs_of_neg (sub_neg.mpr hl), div_eq_iff (sub_pos.mpr (hl.trans hr)).ne']
  unfold right left
  rw [neg_one_pow_eq_ite]
  split <;> rename_i he
  · simp only [he, ite_true] at hrem
    field_simp
    linarith
  · simp only [he, ite_false] at hrem
    field_simp
    linarith
-- END READER corner_secant_eq

-- BEGIN READER corner_slopes_no_limit
/-- The slopes at the corner have no limit as the subdivision is refined. -/
theorem corner_slopes_no_limit :
    ¬ ∃ a : ℝ, Tendsto (fun n => slope corner (left n) (right n)) atTop (𝓝 a) := by
  rintro ⟨a, ha⟩
  simp only [(corner_secant_eq _).2.2] at ha
  -- A shift of one level preserves the limit and reverses the sign.
  have hshift := ha.comp (tendsto_add_atTop_nat 1)
  have hneg : Tendsto (fun n : ℕ => -((-1 : ℝ) ^ n / 3)) atTop (𝓝 a) := by
    simpa only [Function.comp_def, pow_succ, mul_neg_one, neg_div] using hshift
  have heq := tendsto_nhds_unique hneg ha.neg
  have habs : Tendsto (fun _ : ℕ => (1 : ℝ) / 3) atTop (𝓝 |a|) := by
    simpa only [abs_div, abs_pow, abs_neg, abs_one, one_pow,
      abs_of_pos (by norm_num : (0 : ℝ) < 3)] using ha.abs
  have hh := tendsto_nhds_unique habs (tendsto_const_nhds (x := (1 : ℝ) / 3))
  rw [show a = 0 by linarith, abs_zero] at hh
  norm_num at hh
-- END READER corner_slopes_no_limit

end RicciFlow.Poincare.DyadicCorner
