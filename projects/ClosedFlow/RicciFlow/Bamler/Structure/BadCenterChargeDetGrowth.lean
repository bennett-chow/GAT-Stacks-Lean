/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Matrix.LowerTriangularGramNormalizer
import RicciFlow.Analysis.Matrix.EuclideanMatrixEntry
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Determinant growth from operator-norm growth of Gram normalizers

For rank-two positive lower-triangular matrices, the ratio of determinants is
bounded by the square of the Euclidean operator norm of `A * B⁻¹`. Combined
with the sharp relative growth of canonical splitting Gram normalizers on a
strong branch (Bamler III, arXiv:2009.03243v2), this gives polynomial growth
of `det A_ρ` relative to `det A_R`.
-/
set_option autoImplicit false
noncomputable section
open RicciFlow.Analysis.Matrix
namespace RicciFlow.Bamler.Structure

/-- The determinant ratio of two positive lower-triangular `2 × 2` matrices is
at most the squared Euclidean operator norm of `A * B⁻¹`. -/
theorem det_div_det_le_opNorm_sq_of_lowerTriangular
    (A B : Matrix (Fin 2) (Fin 2) ℝ)
    (hA : A.IsLowerTriangular) (hB : B.IsLowerTriangular)
    (hAd : ∀ i, 0 < A i i) (hBd : ∀ i, 0 < B i i) :
    A.det / B.det ≤ ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (A * B⁻¹)‖ ^ 2 := by
  -- Positivity of the diagonal of `A` is not needed for this inequality.
  have _ := hAd
  classical
  have hBdet : 0 < B.det := by
    rw [Matrix.det_of_isLowerTriangular B hB]
    exact Finset.prod_pos fun i _ => hBd i
  let : Invertible B := Matrix.invertibleOfIsUnitDet B (isUnit_iff_ne_zero.mpr hBdet.ne')
  set C := A * B⁻¹ with hCdef
  have hC : C.IsLowerTriangular :=
    hA.mul (Matrix.blockTriangular_inv_of_blockTriangular hB)
  have hCB : C * B = A := Matrix.inv_mul_cancel_right_of_invertible B A
  have hdet : A.det / B.det = C.det := by
    rw [← hCB, Matrix.det_mul, mul_div_assoc, div_self hBdet.ne', mul_one]
  rw [hdet, Matrix.det_of_isLowerTriangular C hC, Fin.prod_univ_two]
  have h0 := abs_entry_le_toEuclideanCLM_norm C 0 0
  have h1 := abs_entry_le_toEuclideanCLM_norm C 1 1
  calc C 0 0 * C 1 1 ≤ |C 0 0| * |C 1 1| := by
        rw [← abs_mul]; exact le_abs_self _
    _ ≤ _ := by
        rw [sq]
        exact mul_le_mul h0 h1 (abs_nonneg _) ((abs_nonneg _).trans h0)

/-- Strong-branch operator-norm growth of the normalizer ratio gives polynomial
growth of the determinant. -/
theorem det_le_of_strong_branch_growth
    {G G' A B : Matrix (Fin 2) (Fin 2) ℝ} {ρ R η : ℝ}
    (hA : IsPositiveLowerGramNormalizer G A)
    (hB : IsPositiveLowerGramNormalizer G' B)
    (hρ : 0 < ρ) (hρR : ρ ≤ R) (hη : 0 ≤ η)
    (hgrowth : ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (A * B⁻¹)‖ ≤
      (2 : ℝ) ^ η * (R / ρ) ^ η) :
    A.det ≤ (4 : ℝ) ^ η * (R / ρ) ^ (2 * η) * B.det := by
  -- The bound holds for every real exponent; `0 ≤ η` is part of the interface.
  have _ := hη
  have hBdet : 0 < B.det := by
    rw [Matrix.det_of_isLowerTriangular B hB.1]
    exact Finset.prod_pos fun i _ => hB.2.1 i
  have hratio := det_div_det_le_opNorm_sq_of_lowerTriangular A B hA.1 hB.1 hA.2.1 hB.2.1
  have hRρ : 0 < R / ρ := div_pos (hρ.trans_le hρR) hρ
  have hsq : ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (A * B⁻¹)‖ ^ 2 ≤
      (4 : ℝ) ^ η * (R / ρ) ^ (2 * η) := by
    have hnn := norm_nonneg (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (A * B⁻¹))
    have h4 : (4 : ℝ) ^ η = (2 : ℝ) ^ η * (2 : ℝ) ^ η := by
      rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
    have h2η : (R / ρ) ^ (2 * η) = (R / ρ) ^ η * (R / ρ) ^ η := by
      rw [← Real.rpow_add hRρ]; ring_nf
    calc _ ≤ ((2 : ℝ) ^ η * (R / ρ) ^ η) ^ 2 := pow_le_pow_left₀ hnn hgrowth 2
      _ = _ := by rw [h4, h2η]; ring
  have := (div_le_iff₀ hBdet).mp (hratio.trans hsq)
  exact this
end RicciFlow.Bamler.Structure
