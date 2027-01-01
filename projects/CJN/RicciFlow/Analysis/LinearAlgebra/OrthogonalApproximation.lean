/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.LinearAlgebra.MatrixNormComparison
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.LinearAlgebra.TriangularQuantitative
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Quantitative orthogonal approximation and its exact Euclidean action.
The construction normalizes the actual row Gram matrix by a positive lower
triangular factor, then uses the checked quantitative normalization bound. -/

noncomputable section
open Finset
open scoped Matrix.Norms.Operator
namespace Matrix

/-- A small row-Gram defect produces an actual orthogonal matrix close to
the original matrix in the infinity operator norm. The explicit constant
depends only on rank and remains valid at rank zero. -/
theorem exists_orthogonal_close_of_row_gram_close {k : ℕ}
    (A : Matrix (Fin k) (Fin k) ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (hsmall : (k : ℝ) * ε ≤ 1 / 2)
    (hclose : ∀ i j, |(A * Aᵀ) i j - if i = j then 1 else 0| ≤ ε) :
    ∃ O : Matrix (Fin k) (Fin k) ℝ, O ∈ orthogonalGroup (Fin k) ℝ ∧
      ‖O - A‖ ≤ (4 * (k : ℝ) ^ 3 *
        (1 + (2 * (k : ℝ) + 1) * (4 * (k : ℝ) + 2) ^ k)) * ε := by
  have hpsd : (A * Aᵀ).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      posSemidef_self_mul_conjTranspose A
  have hdet := det_ne_zero_of_entrywise_close (hsmall.trans_lt (by norm_num)) hclose
  obtain ⟨B, hBt, hBp, _, hB⟩ :=
    (hpsd.posDef_iff_det_ne_zero.mpr hdet).exists_lower_triangular_normalization
  refine ⟨B * A, ?_, ?_⟩
  · rw [mem_orthogonalGroup_iff]
    simpa only [transpose_mul, mul_assoc] using hB
  · have hBnorm := linfty_norm_sub_one_le_of_positive_lower_triangular_normalization
      hBt hBp hε hsmall hclose hB
    have hAnorm : ‖A‖ ≤ (k : ℝ) * 2 := by
      apply linfty_opNorm_le_card_mul_of_apply_le A (by norm_num)
      intro i j
      have hk : 1 ≤ k := by have := i.isLt; omega
      have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
      have heps : ε ≤ 1 / 2 := by nlinarith
      have hdiag := (abs_le.mp (hclose i i)).2
      simp only [ite_true] at hdiag
      have hsum : (A i j) ^ 2 ≤ ∑ b, (A i b) ^ 2 :=
        single_le_sum (fun b _ => sq_nonneg _) (mem_univ j)
      have hdiag' : (∑ b, (A i b) ^ 2) ≤ 1 + ε := by
        simpa only [mul_apply, transpose_apply, ite_true, ← pow_two] using
          (show (A * Aᵀ) i i ≤ 1 + ε by linarith)
      nlinarith [sq_abs (A i j), abs_nonneg (A i j)]
    have heq : B * A - A = (B - 1) * A := by rw [sub_mul, one_mul]
    rw [heq]
    apply (norm_mul_le _ _).trans
    apply (mul_le_mul hBnorm hAnorm (norm_nonneg _) (by positivity)).trans_eq
    ring


/-- The Euclidean linear isometry associated to the original orthogonal
matrix, retaining its exact coordinate action. -/
def orthogonalToEuclideanIsometry {k : ℕ} (O : Matrix (Fin k) (Fin k) ℝ)
    (hO : O ∈ orthogonalGroup (Fin k) ℝ) :
    EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k) := by
  have hleft : Oᵀ * O = 1 := (mem_orthogonalGroup_iff' _ _).mp hO
  have hright : O * Oᵀ = 1 := (mem_orthogonalGroup_iff _ _).mp hO
  let e : EuclideanSpace ℝ (Fin k) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin k) :=
    { O.toEuclideanLin with
      invFun := Oᵀ.toEuclideanLin
      left_inv := by
        intro x
        change (Oᵀ.toEuclideanLin.comp O.toEuclideanLin) x = x
        rw [← toLpLin_mul, hleft, toLpLin_one, LinearMap.id_apply]
      right_inv := by
        intro x
        change (O.toEuclideanLin.comp Oᵀ.toEuclideanLin) x = x
        rw [← toLpLin_mul, hright, toLpLin_one, LinearMap.id_apply] }
  apply e.isometryOfInner
  intro x y
  change inner ℝ (O.toEuclideanLin x) (O.toEuclideanLin y) = inner ℝ x y
  simp only [EuclideanSpace.inner_eq_star_dotProduct, toLpLin_apply,
    star_trivial]
  rw [dotProduct_mulVec, vecMul_mulVec, hleft, vecMul_one]

@[simp] theorem orthogonalToEuclideanIsometry_apply {k : ℕ}
    (O : Matrix (Fin k) (Fin k) ℝ) (hO : O ∈ orthogonalGroup (Fin k) ℝ)
    (v : EuclideanSpace ℝ (Fin k)) :
    orthogonalToEuclideanIsometry O hO v = O.toEuclideanLin v := rfl
end Matrix
