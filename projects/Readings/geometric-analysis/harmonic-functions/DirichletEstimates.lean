/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Scalar estimates for graph volume and positive harmonic functions

The graph calculation starts with a nonnegative squared slope.
The local gradient estimate starts after the geometric maximum test.
-/

namespace RicciFlow.DirichletEstimates

/-- Error after dividing the excess graph density by the squared vertical scale. -/
theorem graph_excess_error {a t : ℝ} (ha : 0 ≤ a) (ht : t ≠ 0) :
    0 ≤ a / 2 - (Real.sqrt (1 + t ^ 2 * a) - 1) / t ^ 2 ∧
    a / 2 - (Real.sqrt (1 + t ^ 2 * a) - 1) / t ^ 2 ≤ t ^ 2 * a ^ 2 / 8 := by
  let b := (Real.sqrt (1 + t ^ 2 * a) - 1) / t ^ 2
  have hsq := Real.sq_sqrt (show 0 ≤ 1 + t ^ 2 * a by positivity)
  have hs : 1 ≤ Real.sqrt (1 + t ^ 2 * a) := by
    nlinarith [Real.sqrt_nonneg (1 + t ^ 2 * a), mul_nonneg (sq_nonneg t) ha]
  have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr hs) (sq_nonneg t)
  have h : 2 * b + t ^ 2 * b ^ 2 = a := by
    dsimp [b]
    field_simp
    nlinarith
  have hd : 0 ≤ a / 2 - b := by nlinarith [mul_nonneg (sq_nonneg t) (sq_nonneg b)]
  have hc : 0 ≤ a ^ 2 - 4 * b ^ 2 := by nlinarith [mul_nonneg hd (show 0 ≤ a + 2 * b by linarith)]
  exact ⟨hd, by change a / 2 - b ≤ _; nlinarith [mul_nonneg (sq_nonneg t) hc]⟩

/-- The scalar inequality at the maximum, with the dimension viewed as a real. -/
theorem cutoff_bound {n R Y : ℝ} (hn : 1 ≤ n) (hR : 0 < R)
    (h : 2 * Y ^ 2 ≤ (4 * n ^ 2 + 24 * n) * R ^ 2 + 8 * n * R * Y) :
    Y ≤ 7 * n * R := by
  have hdim : 0 ≤ n ^ 2 - n := by nlinarith
  have hY : Y ^ 2 ≤ (7 * n * R) ^ 2 := by
    nlinarith [sq_nonneg (Y - 4 * n * R), mul_nonneg hdim (sq_nonneg R), sq_nonneg (n * R)]
  have hnr : 0 ≤ 7 * n * R := by positivity
  nlinarith

/-- A fixed nonnegative slope subject to the estimate on all balls vanishes. -/
theorem slope_zero {C z : ℝ} (hC : 0 ≤ C) (hz : 0 ≤ z)
    (h : ∀ R : ℝ, 0 < R → z ≤ C / R) : z = 0 := by
  by_contra hne
  have hp : 0 < z := lt_of_le_of_ne hz (Ne.symm hne)
  have hR : 0 < (C + 1) / z := by positivity
  have hbad := (le_div_iff₀ hR).mp (h _ hR)
  rw [mul_div_cancel₀ _ hne] at hbad
  linarith

end RicciFlow.DirichletEstimates
