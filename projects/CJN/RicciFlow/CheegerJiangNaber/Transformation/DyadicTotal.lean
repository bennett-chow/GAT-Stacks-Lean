/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Transformation.DyadicWeights

/-! The unweighted pinching sum in the nondegeneration theorem. -/

noncomputable section
open Finset
open scoped ENNReal

namespace CheegerJiangNaber

/-- The total over the natural dyadic scales in `[r,1]`, including scale one. -/
def dyadicPinchingTotal (e : ℝ → ℝ≥0∞) (r : ℝ) : ℝ≥0∞ :=
  ∑' j : ℕ, if r ≤ dyadicScale j then e (dyadicScale j) else 0

theorem dyadicPinchingTotal_eq_weight_zero (e : ℝ → ℝ≥0∞) (r : ℝ) :
    dyadicPinchingTotal e r = dyadicPinchingSum e 0 r := by
  simp only [dyadicPinchingTotal, dyadicPinchingSum, Real.rpow_eq_pow, Real.rpow_zero,
    ENNReal.ofReal_one, one_mul]

/-- At a positive lower scale the unweighted sum is finite in its index set. -/
theorem dyadicPinchingTotal_eq_finite (e : ℝ → ℝ≥0∞) {r : ℝ} (hr : 0 < r) :
    ∃ N : ℕ, dyadicPinchingTotal e r =
      ∑ j ∈ range N, if r ≤ dyadicScale j then e (dyadicScale j) else 0 := by
  simpa only [dyadicPinchingTotal_eq_weight_zero, Real.rpow_eq_pow, Real.rpow_zero,
    ENNReal.ofReal_one, one_mul] using dyadicPinchingSum_eq_finite e 0 hr

/-- Increasing the lower scale removes nonnegative terms. -/
theorem dyadicPinchingTotal_antitone (e : ℝ → ℝ≥0∞) : Antitone (dyadicPinchingTotal e) := by
  intro r s hrs
  apply ENNReal.tsum_le_tsum
  intro j
  by_cases hs : s ≤ dyadicScale j
  · rw [ite_eq_left hs, ite_eq_left (hrs.trans hs)]
  · rw [ite_eq_right hs]
    exact bot_le

/-- Every active scale is controlled by the total, including its possible
infinite value when no independent tuple exists. -/
theorem pinching_le_dyadicPinchingTotal (e : ℝ → ℝ≥0∞) {r : ℝ} (j : ℕ)
    (hj : r ≤ dyadicScale j) : e (dyadicScale j) ≤ dyadicPinchingTotal e r := by
  have h := ENNReal.le_tsum j (f := fun j : ℕ =>
    if r ≤ dyadicScale j then e (dyadicScale j) else 0)
  simpa only [ite_eq_left hj, dyadicPinchingTotal] using h

end CheegerJiangNaber
