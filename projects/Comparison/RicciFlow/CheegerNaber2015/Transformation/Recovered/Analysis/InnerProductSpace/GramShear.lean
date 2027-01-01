/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic

/-! Actual subtraction of a first-frame combination cancels centered mixed Gram entries. -/
noncomputable section
open Finset
namespace InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Subtracting the coefficient-weighted first frame expresses corrected mixed
entries using the centered mixed error and the first Gram error. -/
theorem inner_sub_sum_smul_eq_centered_gram_error {n : ℕ}
    (u : Fin n → E) (w : E) (c : Fin n → ℝ) (a : Fin n) :
    inner ℝ (u a) (w - ∑ b, c b • u b) =
      (inner ℝ (u a) w - c a) -
        ∑ b, c b * (inner ℝ (u a) (u b) - if a = b then 1 else 0) := by
  classical
  have hs : (∑ b, c b * (inner ℝ (u a) (u b) - if a = b then 1 else 0)) =
      (∑ b, c b * inner ℝ (u a) (u b)) - c a := by
    simp [mul_sub, Finset.sum_sub_distrib]
  rw [hs, inner_sub_right, inner_sum]
  simp only [real_inner_smul_right]
  ring1

/-- Bounded coefficients control corrected mixed errors without invertibility,
linear independence, or convergence of the coefficients themselves. -/
theorem abs_inner_sub_sum_smul_le_gram_errors {n : ℕ}
    (u : Fin n → E) (w : E) (c : Fin n → ℝ) {C : ℝ}
    (hc : ∀ b, |c b| ≤ C) (a : Fin n) :
    |inner ℝ (u a) (w - ∑ b, c b • u b)| ≤
      |inner ℝ (u a) w - c a| +
        C * ∑ b, |inner ℝ (u a) (u b) - if a = b then 1 else 0| := by
  rw [inner_sub_sum_smul_eq_centered_gram_error]
  apply (abs_sub _ _).trans
  refine add_le_add le_rfl ?_
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro b _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (hc b) (abs_nonneg _)

/-- The same subtraction retains an explicit original norm bound, including
an empty first frame. -/
theorem norm_sub_sum_smul_le_of_coefficients {n : ℕ}
    (u : Fin n → E) (w : E) (c : Fin n → ℝ) {C : ℝ}
    (hc : ∀ b, |c b| ≤ C) :
    ‖w - ∑ b, c b • u b‖ ≤ ‖w‖ + C * ∑ b, ‖u b‖ := by
  apply (norm_sub_le _ _).trans
  refine add_le_add le_rfl ?_
  apply (norm_sum_le _ _).trans
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro b _
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hc b) (norm_nonneg _)
end InnerProductSpace
