/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.RowCol
import Mathlib.Tactic

/-! The actual last-row correction and positive scaling as a lower triangular matrix. -/
noncomputable section
open Finset
namespace Matrix

/-- Preserve the first coordinates and replace the last by its corrected value
multiplied by the scale. -/
def lastRowCorrection {n : ℕ} (c : Fin n → ℝ) (s : ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ).updateRow
    (Fin.last n) (Fin.snoc (fun a => -s * c a) s)

/-- Positive last-coordinate scaling gives a positive lower triangular matrix
with determinant exactly that scale, including the one-coordinate case. -/
theorem lastRowCorrection_triangular_positive_det {n : ℕ} (c : Fin n → ℝ)
    {s : ℝ} (hs : 0 < s) :
    (lastRowCorrection c s).IsLowerTriangular ∧
      (∀ i, 0 < lastRowCorrection c s i i) ∧ (lastRowCorrection c s).det = s := by
  have ht : (lastRowCorrection c s).IsLowerTriangular := by
    intro i j hij
    change i < j at hij
    have hi : i ≠ Fin.last n := by
      intro he
      subst i
      exact (not_lt_of_ge (Fin.le_last j)) hij
    simp [lastRowCorrection, updateRow_ne hi, ne_of_lt hij]
  have hd (i : Fin (n + 1)) : lastRowCorrection c s i i =
      if i = Fin.last n then s else 1 := by
    by_cases hi : i = Fin.last n
    · subst i
      simp [lastRowCorrection]
    · simp [lastRowCorrection, hi]
  refine ⟨ht, ?_, ?_⟩
  · intro i
    rw [hd]
    split_ifs <;> positivity
  · rw [det_of_isLowerTriangular _ ht, Fin.prod_univ_castSucc]
    simp [hd]

/-- The explicit matrix acts on the original scalar coordinates by the stated
last-row subtraction and positive or negative scale. -/
theorem lastRowCorrection_mulVec {n : ℕ} (c : Fin n → ℝ) (s : ℝ)
    (u : Fin n → ℝ) (f : ℝ) :
    lastRowCorrection c s *ᵥ Fin.snoc u f =
      Fin.snoc u (s * (f - ∑ a, c a * u a)) := by
  classical
  ext i
  refine Fin.lastCases ?_ (fun a => ?_) i
  · simp only [mulVec, dotProduct, lastRowCorrection, updateRow_self,
      Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum]
    ring1
  · simp only [mulVec, dotProduct, Fin.snoc_castSucc, lastRowCorrection,
      updateRow_ne (Fin.castSucc_ne_last a)]
    change ((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *ᵥ Fin.snoc u f) a.castSucc = u a
    rw [Matrix.one_mulVec, Fin.snoc_castSucc]

/-- Entrywise distance to the identity is controlled by the coefficient size
and the last scale's distance to one. -/
theorem abs_lastRowCorrection_sub_one_le {n : ℕ} (c : Fin n → ℝ) (s : ℝ)
    {C : ℝ} (hC : 0 ≤ C) (hc : ∀ a, |c a| ≤ C) (i j : Fin (n + 1)) :
    |lastRowCorrection c s i j - (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) i j| ≤
      max (|s| * C) |s - 1| := by
  by_cases hi : i = Fin.last n
  · subst i
    refine Fin.lastCases ?_ (fun a => ?_) j
    · simp [lastRowCorrection]
    · simp only [lastRowCorrection, updateRow_self, Fin.snoc_castSucc,
        Matrix.one_apply_ne ((Fin.castSucc_ne_last a).symm), sub_zero, abs_mul, abs_neg]
      exact (mul_le_mul_of_nonneg_left (hc a) (abs_nonneg _)).trans (le_max_left _ _)
  · simp only [lastRowCorrection, updateRow_ne hi, sub_self, abs_zero]
    exact (mul_nonneg (abs_nonneg s) hC).trans (le_max_left _ _)
end Matrix
