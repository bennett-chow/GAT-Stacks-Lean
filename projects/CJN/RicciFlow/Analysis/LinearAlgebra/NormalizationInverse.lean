/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.LinearAlgebra.MatrixNormComparison
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.LinearAlgebra.TriangularNormalization

/-! Inverse and determinant bounds from exact triangular Gram normalization. -/

noncomputable section
open Finset
open scoped Matrix.Norms.Operator
namespace Matrix

/-- Exact row Gram normalization identifies the original form with the inverse
normalizer's row Gram matrix. -/
theorem gram_eq_inv_mul_transpose_of_normalization {k : ℕ}
    {A G : Matrix (Fin k) (Fin k) ℝ} (hA : A.det ≠ 0)
    (hnorm : A * G * Aᵀ = 1) : G = A⁻¹ * (A⁻¹)ᵀ := by
  have hleft : A⁻¹ * A = 1 := nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hA)
  have ht : Aᵀ * (A⁻¹)ᵀ = 1 := by rw [← transpose_mul, hleft, transpose_one]
  have hh := congrArg (fun T => A⁻¹ * T * (A⁻¹)ᵀ) hnorm
  simpa only [mul_assoc, ← mul_assoc A⁻¹ A, hleft, one_mul, ht, mul_one] using hh

/-- Bounded diagonal of the original Gram form controls every inverse entry.
This uses exact normalization, not a lower bound on the normalizer's norm. -/
theorem abs_inv_apply_le_of_normalization {k : ℕ}
    {A G : Matrix (Fin k) (Fin k) ℝ} {L : ℝ} (hL : 0 ≤ L) (hA : A.det ≠ 0)
    (hnorm : A * G * Aᵀ = 1) (hG : ∀ i, G i i ≤ L ^ 2) (i j : Fin k) :
    |A⁻¹ i j| ≤ L := by
  have hg := gram_eq_inv_mul_transpose_of_normalization hA hnorm
  have hrow : (∑ b, (A⁻¹ i b) ^ 2) ≤ L ^ 2 := by
    calc
      _ = (A⁻¹ * (A⁻¹)ᵀ) i i := by simp [Matrix.mul_apply, pow_two]
      _ = G i i := congrArg (fun T => T i i) hg.symm
      _ ≤ _ := hG i
  have hsingle : (A⁻¹ i j) ^ 2 ≤ ∑ b, (A⁻¹ i b) ^ 2 :=
    single_le_sum (fun b _ => sq_nonneg _) (mem_univ j)
  apply (sq_le_sq₀ (abs_nonneg _) hL).mp
  simpa only [sq_abs] using hsingle.trans hrow

/-- The infinity operator inverse bound has only a rank factor. -/
theorem linfty_norm_inv_le_of_normalization {k : ℕ}
    {A G : Matrix (Fin k) (Fin k) ℝ} {L : ℝ} (hL : 0 ≤ L) (hA : A.det ≠ 0)
    (hnorm : A * G * Aᵀ = 1) (hG : ∀ i, G i i ≤ L ^ 2) :
    ‖A⁻¹‖ ≤ (k : ℝ) * L :=
  linfty_opNorm_le_card_mul_of_apply_le A⁻¹ hL
    (abs_inv_apply_le_of_normalization hL hA hnorm hG)

/-- Triangular exact normalization gives a determinant lower bound from the
original diagonal Gram bounds. No lower operator-norm inference is used. -/
theorem det_lower_of_positive_triangular_normalization {k : ℕ}
    {A G : Matrix (Fin k) (Fin k) ℝ} {L : ℝ} (hL : 0 < L)
    (htri : A.IsLowerTriangular) (hdet : 0 < A.det)
    (hnorm : A * G * Aᵀ = 1) (hG : ∀ i, G i i ≤ L ^ 2) :
    (L ^ k)⁻¹ ≤ A.det := by
  let : Invertible A := invertibleOfIsUnitDet A (isUnit_iff_ne_zero.mpr hdet.ne')
  have htriInv : A⁻¹.IsLowerTriangular := blockTriangular_inv_of_blockTriangular htri
  have hbound : |A⁻¹.det| ≤ L ^ k := by
    rw [det_of_isLowerTriangular _ htriInv, abs_prod]
    calc
      _ ≤ ∏ _i : Fin k, L  := prod_le_prod₀ (fun i _ => abs_nonneg _)
        (fun i _ => abs_inv_apply_le_of_normalization hL.le hdet.ne' hnorm hG i i)
      _ = _ := by simp
  have hinv : A.det⁻¹ ≤ L ^ k := by
    simpa only [det_nonsing_inv, Ring.inverse_eq_inv, abs_inv, abs_of_pos hdet] using hbound
  exact (inv_le_comm₀ (pow_pos hL k) hdet).mpr hinv

end Matrix
