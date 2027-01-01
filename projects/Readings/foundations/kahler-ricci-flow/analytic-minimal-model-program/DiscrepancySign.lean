/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Splitting the discrepancy signs

The coefficients aᵢ have both signs, and we have only a lower
curvature bound for each logarithm. Keep the positive coefficients
in the correction. Both required lower bounds use the same constant.
-/

namespace Real

variable {ι : Type*} [Fintype ι] {a d C : ι → ℝ} {B t R L : ℝ}

/-- Each corrected diagonal entry and each term left over after
subtracting a signed discrepancy are nonnegative. -/
theorem discrepancy_terms {b D A : ℝ} (bound : -A ≤ D) (ha : 0 ≤ A) :
    0 ≤ |b| * A + max b 0 * D ∧ b * D ≤ |b| * A + max b 0 * D := by
  rcases le_total 0 b with h | h
  · rw [abs_of_nonneg h, max_eq_left h]
    constructor
    · linarith [mul_le_mul_of_nonneg_left bound h]
    · linarith [mul_nonneg h ha]
  · rw [abs_of_nonpos h, max_eq_right h, zero_mul, add_zero]
    exact ⟨mul_nonneg (neg_nonneg.mpr h) ha, by
      linarith [mul_le_mul_of_nonpos_left bound h]⟩

/-- Write R for the smooth part including the old input. In a unit
solution direction t is the value of the reference metric. -/
theorem discrepancy_split (ht : 0 ≤ t) (hb : 0 ≤ B) (hc : ∀ j, 0 ≤ C j)
    (bound : ∀ j, -(C j * t) ≤ d j) (smooth : -(B * t) ≤ R) :
    0 ≤ (B + ∑ j, |a j| * C j) * t + ∑ j, max (a j) 0 * d j ∧
    -L - ((B + ∑ j, |a j| * C j) * t + ∑ j, max (a j) 0 * d j) ≤
      -L + R - ∑ j, a j * d j := by
  have term (j : ι) := discrepancy_terms (b := a j) (bound j) (mul_nonneg (hc j) ht)
  have id : (B + ∑ j, |a j| * C j) * t + ∑ j, max (a j) 0 * d j =
      B * t + ∑ j, (|a j| * (C j * t) + max (a j) 0 * d j) := by
    rw [add_mul, Finset.sum_add_distrib, Finset.sum_mul, add_assoc]
    simp only [mul_assoc]
  rw [id]
  constructor
  · exact add_nonneg (mul_nonneg hb ht) (Finset.sum_nonneg fun j _ => (term j).1)
  · have le := Finset.sum_le_sum (s := Finset.univ) fun j _ => (term j).2
    linarith

end Real
