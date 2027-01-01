/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.Matrix.LDL

/-! The positive lower triangular normalizer of a finite positive definite Gram matrix.
The matrix equation is the finite algebraic content of Bamler, arXiv:2009.03243v2,
`eq_ONB_y` and its Gram–Schmidt paragraph. -/

namespace RicciFlow.Analysis.Matrix

open _root_.Matrix

/-- A lower triangular change of rows with positive diagonal that normalizes `G`. -/
def IsPositiveLowerGramNormalizer {k : ℕ}
    (G A : Matrix (Fin k) (Fin k) ℝ) : Prop :=
  A.IsLowerTriangular ∧ (∀ i, 0 < A i i) ∧ A * G * A.transpose = 1

private theorem lower_mul_diag {k : ℕ} {A B : Matrix (Fin k) (Fin k) ℝ}
    (hA : A.IsLowerTriangular) (hB : B.IsLowerTriangular) (i : Fin k) :
    (A * B) i i = A i i * B i i := by
  classical
  change ∑ j, A i j * B j i = _
  apply Finset.sum_eq_single i
  · intro j _ hji
    rcases lt_or_gt_of_ne hji with h | h
    · rw [hB h, mul_zero]
    · rw [hA h, zero_mul]
  · simp

private theorem lowerInv_diag {k : ℕ} {G : Matrix (Fin k) (Fin k) ℝ}
    (hG : G.PosDef) (i : Fin k) : LDL.lowerInv hG i i = 1 := by
  let := G.transpose.toNormedAddCommGroup hG.transpose
  let := G.transpose.toInnerProductSpace hG.transpose.posSemidef
  have h := congrArg (fun v : Fin k → ℝ => v i)
    (InnerProductSpace.gramSchmidt_def'' ℝ (Pi.basisFun ℝ (Fin k)) i)
  have hz : ∀ j ∈ Finset.Iio i,
      InnerProductSpace.gramSchmidt ℝ (Pi.basisFun ℝ (Fin k)) j i = 0 := by
    intro j hj
    simpa only [Pi.basisFun_repr] using
      InnerProductSpace.gramSchmidt_triangular (𝕜 := ℝ) (Finset.mem_Iio.mp hj)
        (Pi.basisFun ℝ (Fin k))
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
  conv_rhs at h =>
    arg 2
    equals 0 =>
      apply Finset.sum_eq_zero
      intro j hj
      rw [hz j hj, mul_zero]
  rw [add_zero] at h
  simpa only [LDL.lowerInv, Pi.basisFun_apply, Pi.single_eq_same] using h.symm

private theorem exists_normalizer {k : ℕ} (G : Matrix (Fin k) (Fin k) ℝ)
    (hG : G.PosDef) : ∃ A, IsPositiveLowerGramNormalizer G A := by
  classical
  let L := LDL.lowerInv hG
  let d := LDL.diagEntries hG
  have hL : L.IsLowerTriangular := LDL.isLowerTriangular_lowerInv hG
  have hd : ∀ i, 0 < d i := by
    have hp := hG.mul_mul_conjTranspose_same
      (Matrix.vecMul_injective_of_isUnit (isUnit_of_invertible L))
    rw [← LDL.diag_eq_lowerInv_conj hG] at hp
    intro i
    simpa [LDL.diag, d] using hp.diag_pos (i := i)
  let D : Matrix (Fin k) (Fin k) ℝ := diagonal (fun i => (Real.sqrt (d i))⁻¹)
  refine ⟨D * L, (blockTriangular_diagonal _).mul hL, ?_, ?_⟩
  · intro i
    simp only [D, diagonal_mul, L, lowerInv_diag hG, mul_one]
    exact inv_pos.mpr (Real.sqrt_pos.2 (hd i))
  · have he : L * G * L.transpose = diagonal d := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, LDL.diag, L, d] using
        (LDL.diag_eq_lowerInv_conj hG).symm
    calc
      (D * L) * G * (D * L).transpose = D * (L * G * L.transpose) * D := by
        simp only [transpose_mul, D, diagonal_transpose, Matrix.mul_assoc]
      _ = D * diagonal d * D := by rw [he]
      _ = 1 := by
        dsimp only [D]
        rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
        ext i j
        by_cases hij : i = j
        · subst j
          simp only [diagonal_apply_eq, one_apply_eq]
          have hs := Real.sq_sqrt (le_of_lt (hd i))
          have hn : Real.sqrt (d i) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (hd i))
          field_simp
          nlinarith
        · simp [diagonal_apply_ne _ hij, one_apply_ne hij]

private theorem lower_orthogonal_eq_one {k : ℕ} {C : Matrix (Fin k) (Fin k) ℝ}
    (hC : C.IsLowerTriangular) (hp : ∀ i, 0 < C i i)
    (ho : C * C.transpose = 1) : C = 1 := by
  classical
  let := invertibleOfRightInverse C C.transpose ho
  have hi : C⁻¹ = C.transpose := Matrix.inv_eq_right_inv ho
  have ht : C.transpose.IsLowerTriangular := by
    rw [← hi]
    exact blockTriangular_inv_of_blockTriangular hC
  have hz : ∀ i j, i ≠ j → C i j = 0 := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact hC h
    · exact ht h
  ext i j
  by_cases hij : i = j
  · subst j
    have he := congrArg (fun M : Matrix (Fin k) (Fin k) ℝ => M i i) ho
    have hs : C i i * C i i = 1 := by
      simpa only [lower_mul_diag hC ht, transpose_apply, one_apply_eq] using he
    simp only [one_apply_eq]
    nlinarith [hp i]
  · simpa only [one_apply_ne hij] using hz i j hij

private theorem normalizer_unique {k : ℕ} {G A B : Matrix (Fin k) (Fin k) ℝ}
    (hA : IsPositiveLowerGramNormalizer G A)
    (hB : IsPositiveLowerGramNormalizer G B) : A = B := by
  classical
  let := invertibleOfRightInverse B (G * B.transpose)
    (by simpa only [Matrix.mul_assoc] using hB.2.2)
  let C := A * B⁻¹
  have hC : C.IsLowerTriangular := hA.1.mul (blockTriangular_inv_of_blockTriangular hB.1)
  have hCB : C * B = A := Matrix.inv_mul_cancel_right_of_invertible B A
  have hp : ∀ i, 0 < C i i := by
    intro i
    have he := congrArg (fun M : Matrix (Fin k) (Fin k) ℝ => M i i) hCB
    rw [lower_mul_diag hC hB.1] at he
    exact (mul_pos_iff_of_pos_right (hB.2.1 i)).mp (he.symm ▸ hA.2.1 i)
  have hg : G = B⁻¹ * B.transpose⁻¹ := by
    have he := congrArg (fun M : Matrix (Fin k) (Fin k) ℝ => B⁻¹ * M * B.transpose⁻¹) hB.2.2
    simpa only [Matrix.mul_assoc, Matrix.inv_mul_cancel_left_of_invertible,
      Matrix.mul_inv_cancel_right_of_invertible, Matrix.mul_inv_of_invertible,
      Matrix.one_mul, Matrix.mul_one] using he
  have ho : C * C.transpose = 1 := by
    calc
      C * C.transpose = A * (B⁻¹ * B.transpose⁻¹) * A.transpose := by
        simp only [C, transpose_mul, transpose_nonsing_inv, Matrix.mul_assoc]
      _ = 1 := by rw [← hg]; exact hA.2.2
  have hc := lower_orthogonal_eq_one hC hp ho
  simpa only [hc, Matrix.one_mul] using hCB.symm

/-- Every finite real positive definite Gram matrix has exactly one positive lower
triangular normalizer. This includes the empty matrix. -/
theorem existsUnique_positiveLowerGramNormalizer {k : ℕ}
    (G : Matrix (Fin k) (Fin k) ℝ) (hG : G.PosDef) :
    ∃! A, IsPositiveLowerGramNormalizer G A := by
  obtain ⟨A, hA⟩ := exists_normalizer G hG
  exact ⟨A, hA, fun B hB => normalizer_unique hB hA⟩

end RicciFlow.Analysis.Matrix
