/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.LinearAlgebra.TriangularNormalization
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Matrix.Normed

/-! Quantitative row bounds from entrywise Gram errors. -/

namespace Matrix
open Finset
variable {n : ℕ}

/-- Entrywise errors from the identity bound the associated quadratic-form
error in the Euclidean squared norm, with dimension factor n. -/
theorem abs_dotProduct_sub_self_le_of_entrywise_close
    {G : Matrix (Fin n) (Fin n) ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (hG : ∀ i j, |G i j - if i = j then 1 else 0| ≤ ε) (x : Fin n → ℝ) :
    |x ⬝ᵥ (G *ᵥ x) - ∑ i, (x i) ^ 2| ≤ (n : ℝ) * ε * ∑ i, (x i) ^ 2 := by
  have hid : x ⬝ᵥ ((1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ x) = ∑ i, (x i) ^ 2 := by
    simp [dotProduct, pow_two]
  have herr : x ⬝ᵥ (G *ᵥ x) - ∑ i, (x i) ^ 2 =
      ∑ i, ∑ j, x i * (G i j - if i = j then 1 else 0) * x j := by
    rw [← hid, ← dotProduct_sub, ← sub_mulVec]
    simp [dotProduct, mulVec, mul_sum, mul_assoc, Matrix.one_apply]
  have hcs : (∑ i, |x i|) ^ 2 ≤ (n : ℝ) * ∑ i, (x i) ^ 2 := by
    simpa only [card_univ, Fintype.card_fin, sq_abs] using
      (sq_sum_le_card_mul_sum_sq (s := univ) (f := fun i => |x i|))
  rw [herr]
  calc
    |∑ i, ∑ j, x i * (G i j - if i = j then 1 else 0) * x j|
        ≤ ∑ i, ∑ j, |x i| * ε * |x j| := by
      apply le_trans (abs_sum_le_sum_abs _ _)
      apply sum_le_sum
      intro i _
      apply le_trans (abs_sum_le_sum_abs _ _)
      apply sum_le_sum
      intro j _
      rw [abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hG i j) (abs_nonneg _)) (abs_nonneg _)
    _ = ε * (∑ i, |x i|) ^ 2 := by
      simp only [← mul_sum, ← sum_mul, pow_two]
      ring
    _ ≤ ε * ((n : ℝ) * ∑ i, (x i) ^ 2) := mul_le_mul_of_nonneg_left hcs hε
    _ = (n : ℝ) * ε * ∑ i, (x i) ^ 2 := by ring

/-- The rows of an exact Gram normalization have a uniform Euclidean size
bound. This does not yet estimate their distance from the identity. -/
theorem row_sq_sum_le_of_normalization
    {A G : Matrix (Fin n) (Fin n) ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (hsmall : (n : ℝ) * ε < 1)
    (hG : ∀ i j, |G i j - if i = j then 1 else 0| ≤ ε)
    (hA : A * G * A.transpose = 1) (i : Fin n) :
    (∑ j, (A i j) ^ 2) ≤ (1 - (n : ℝ) * ε)⁻¹ := by
  have hrow : A i ⬝ᵥ (G *ᵥ A i) = 1 := by
    have hh := congrArg (fun T : Matrix (Fin n) (Fin n) ℝ => T i i) hA
    have heq : (A * G * A.transpose) i i = A i ⬝ᵥ (G *ᵥ A i) := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, mulVec,
        mul_sum, sum_mul, mul_assoc]
      rw [Finset.sum_comm]
    simpa only [heq, one_apply_eq] using hh
  have hb := abs_dotProduct_sub_self_le_of_entrywise_close hε hG (A i)
  rw [hrow] at hb
  have hden : 0 < 1 - (n : ℝ) * ε := sub_pos.mpr hsmall
  rw [inv_eq_one_div]
  apply (le_div_iff₀ hden).mpr
  have hh := (abs_le.mp hb).1
  nlinarith
open scoped Matrix.Norms.Operator in
/-- Each absolute row sum is bounded by the canonical ℓ∞ operator norm. -/
theorem sum_norm_row_le_linfty_opNorm {m n α : Type*} [Fintype m] [Fintype n]
    [SeminormedAddCommGroup α] (A : Matrix m n α) (i : m) :
    (∑ j, ‖A i j‖) ≤ ‖A‖ := by
  rw [linfty_opNorm_def]
  have h := Finset.le_sup (f := fun i => ∑ j, ‖A i j‖₊) (mem_univ i)
  have h' := (show ((∑ j, ‖A i j‖₊ : NNReal) : ℝ) ≤
    ((univ.sup fun i => ∑ j, ‖A i j‖₊ : NNReal) : ℝ) from h)
  simpa only [NNReal.coe_sum, coe_nnnorm] using h'
end Matrix
