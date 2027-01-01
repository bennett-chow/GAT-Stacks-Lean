/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.LinearAlgebra.TriangularNormalization

/-! Hadamard's inequality for positive semidefinite real matrices. -/
noncomputable section
open Matrix Finset

/-- Hadamard's determinant inequality for a positive semidefinite real matrix,
including singular matrices and the empty matrix. -/
theorem Matrix.PosSemidef.det_le_prod_diag {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ}
    (hG : G.PosSemidef) : G.det ≤ ∏ i, G i i := by
  classical
  by_cases hzero : G.det = 0
  · rw [hzero]
    exact prod_nonneg fun i _ => hG.diag_nonneg
  obtain ⟨A, hAt, _, hAd, hA⟩ :=
    (hG.posDef_iff_det_ne_zero.mpr hzero).exists_lower_triangular_normalization
  let : Invertible A := Matrix.invertibleOfIsUnitDet A (isUnit_iff_ne_zero.mpr hAd.ne')
  let L := A⁻¹
  have hLt : L.IsLowerTriangular := blockTriangular_inv_of_blockTriangular hAt
  have hLA : L * A = 1 := inv_mul_of_invertible A
  have hLL : L * L.transpose = G := by
    calc
      L * L.transpose = L * (A * G * A.transpose) * L.transpose := by rw [hA, mul_one]
      _ = (L * A) * G * (L * A).transpose := by
        simp only [Matrix.transpose_mul, mul_assoc]
      _ = G := by rw [hLA, one_mul, transpose_one, mul_one]
  have hdiag (i : Fin n) : (L i i) ^ 2 ≤ G i i := by
    have heq := congrArg (fun T : Matrix (Fin n) (Fin n) ℝ => T i i) hLL
    simp only [Matrix.mul_apply, Matrix.transpose_apply, ← pow_two] at heq
    rw [← heq]
    exact single_le_sum (fun j _ => sq_nonneg (L i j)) (mem_univ i)
  calc
    G.det = L.det ^ 2 := by rw [← hLL, Matrix.det_mul, Matrix.det_transpose, pow_two]
    _ = ∏ i, (L i i) ^ 2 := by rw [Matrix.det_of_isLowerTriangular L hLt, prod_pow]
    _ ≤ ∏ i, G i i := prod_le_prod₀ (fun i _ => sq_nonneg _) (fun i _ => hdiag i)

