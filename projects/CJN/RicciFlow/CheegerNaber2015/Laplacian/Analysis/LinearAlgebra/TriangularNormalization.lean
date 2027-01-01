/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.Analysis.Matrix.PosDef

/-! Lower triangular positive-diagonal normalization of independent real vectors. -/
noncomputable section
open InnerProductSpace Module Finset Matrix

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {n : ℕ}

private theorem gramSchmidt_repr_diagonal (b : Basis (Fin n) ℝ E) (i : Fin n) :
    b.repr (gramSchmidt ℝ b i) i = 1 := by
  have h := congrArg (fun v : E => b.repr v i) (gramSchmidt_def'' ℝ b i)
  have hsum : (∑ j ∈ Iio i,
      (inner ℝ (gramSchmidt ℝ b j) (b i) / ‖gramSchmidt ℝ b j‖ ^ 2) *
        b.repr (gramSchmidt ℝ b j) i) = 0 := by
    apply sum_eq_zero
    intro j hj
    rw [gramSchmidt_triangular (mem_Iio.mp hj) b, mul_zero]
  simpa only [map_add, map_sum, map_smul, Finsupp.add_apply, Finsupp.finsetSum_apply,
    Finsupp.smul_apply, smul_eq_mul, b.repr_self, Finsupp.single_eq_same,
    RCLike.ofReal_real_eq_id, id_eq, hsum, add_zero] using h.symm

/-- Every real basis can be orthonormalized by a lower triangular matrix whose
diagonal entries are strictly positive. The rows act on the original vectors. -/
theorem Module.Basis.exists_lower_triangular_positive_orthonormal (b : Basis (Fin n) ℝ E) :
    ∃ A : Matrix (Fin n) (Fin n) ℝ,
      A.IsLowerTriangular ∧ (∀ i, 0 < A i i) ∧ 0 < A.det ∧
      Orthonormal ℝ (fun i => ∑ j, A i j • b j) := by
  let A : Matrix (Fin n) (Fin n) ℝ := fun i j => b.repr (gramSchmidtNormed ℝ b i) j
  have hrow (i : Fin n) : (∑ j, A i j • b j) = gramSchmidtNormed ℝ b i :=
    b.sum_repr _
  have htri : A.IsLowerTriangular := by
    intro i j hij
    change i < j at hij
    simp only [A, gramSchmidtNormed, map_smul, Finsupp.smul_apply, smul_eq_mul,
      gramSchmidt_triangular hij b, mul_zero]
  have hpos (i : Fin n) : 0 < A i i := by
    change 0 < b.repr (gramSchmidtNormed ℝ b i) i
    rw [gramSchmidtNormed, map_smul, Finsupp.smul_apply, smul_eq_mul,
      gramSchmidt_repr_diagonal, mul_one]
    exact inv_pos.mpr (norm_pos_iff.mpr (gramSchmidt_ne_zero i b.linearIndependent))
  refine ⟨A, htri, hpos, ?_, ?_⟩
  · rw [Matrix.det_of_isLowerTriangular A htri]
    exact prod_pos fun i _ => hpos i
  · simpa only [hrow] using gramSchmidtNormed_orthonormal b.linearIndependent

/-- Independent finite families, including families in an infinite-dimensional
real inner product space, admit the same triangular orthonormalization. -/
theorem LinearIndependent.exists_lower_triangular_positive_orthonormal
    {v : Fin n → E} (hv : LinearIndependent ℝ v) :
    ∃ A : Matrix (Fin n) (Fin n) ℝ,
      A.IsLowerTriangular ∧ (∀ i, 0 < A i i) ∧ 0 < A.det ∧
      Orthonormal ℝ (fun i => ∑ j, A i j • v j) := by
  obtain ⟨A, htri, hpos, hdet, hon⟩ := (Basis.span hv).exists_lower_triangular_positive_orthonormal
  refine ⟨A, htri, hpos, hdet, ?_⟩
  have hh := hon.comp_linearIsometry (Submodule.subtypeₗᵢ (Submodule.span ℝ (Set.range v)))
  simpa only [Submodule.coe_subtypeₗᵢ, Submodule.coe_subtype, Function.comp_def,
    Submodule.coe_sum, Submodule.coe_smul, Basis.coe_span_apply] using hh

/-- An entrywise error from the identity below the reciprocal matrix size
forces a nonzero determinant. This estimate does not require symmetry. -/
theorem Matrix.det_ne_zero_of_entrywise_close {G : Matrix (Fin n) (Fin n) ℝ} {ε : ℝ}
    (hsmall : (n : ℝ) * ε < 1)
    (hclose : ∀ i j, |G i j - if i = j then 1 else 0| ≤ ε) :
    G.det ≠ 0 := by
  apply det_ne_zero_of_sum_row_lt_diag
  intro i
  have hn : 1 ≤ n := by have hh := i.isLt; omega
  have hdiag : 1 - ε ≤ ‖G i i‖ := by
    have hh := (abs_le.mp (hclose i i)).1
    simp only [ite_true] at hh
    rw [Real.norm_eq_abs]
    exact (by linarith : 1 - ε ≤ G i i).trans (le_abs_self _)
  calc
    ∑ j ∈ univ.erase i, ‖G i j‖ ≤ ∑ _j ∈ univ.erase i, ε := by
      apply sum_le_sum
      intro j hj
      have hne : i ≠ j := (mem_erase.mp hj).1.symm
      simpa only [Real.norm_eq_abs, hne, ite_false, sub_zero]
        using hclose i j
    _ = ((n : ℝ) - 1) * ε := by
      simp only [sum_const, nsmul_eq_mul, card_erase_of_mem (mem_univ i), card_univ,
        Fintype.card_fin, Nat.cast_sub hn, Nat.cast_one]
    _ < 1 - ε := by nlinarith
    _ ≤ ‖G i i‖ := hdiag

/-- Every positive definite real matrix has a lower triangular normalization
with positive diagonal and positive determinant. The row-action identity is
A G Aᵀ = 1, matching the normalization of averaged gradient Gram matrices. -/
theorem Matrix.PosDef.exists_lower_triangular_normalization
    {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef) :
    ∃ A : Matrix (Fin n) (Fin n) ℝ,
      A.IsLowerTriangular ∧ (∀ i, 0 < A i i) ∧ 0 < A.det ∧ A * G * A.transpose = 1 := by
  let : SeminormedAddCommGroup (Fin n → ℝ) := G.toSeminormedAddCommGroup hG.posSemidef
  let : NormedAddCommGroup (Fin n → ℝ) := G.toNormedAddCommGroup hG
  let : InnerProductSpace ℝ (Fin n → ℝ) := G.toInnerProductSpace hG.posSemidef
  obtain ⟨A, htri, hpos, hdet, hon⟩ :=
    (Pi.basisFun ℝ (Fin n)).exists_lower_triangular_positive_orthonormal
  have hrow (i : Fin n) : (∑ j, A i j • Pi.basisFun ℝ (Fin n) j) = A i := by
    ext k
    simp [Pi.single_apply]
  have honA : Orthonormal ℝ (fun i => A i) := by simpa only [hrow] using hon
  refine ⟨A, htri, hpos, hdet, ?_⟩
  ext i j
  have hh := (orthonormal_iff_ite.mp honA) i j
  change (G *ᵥ A j) ⬝ᵥ A i = if i = j then 1 else 0 at hh
  rw [Matrix.one_apply]
  rw [← hh]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct,
    sum_mul]
  rw [sum_comm]
  congr 1
  ext k
  apply sum_congr rfl
  intro l _
  ring

private theorem lower_triangular_orthogonal_off_diagonal
    {C : Matrix (Fin n) (Fin n) ℝ} (htri : C.IsLowerTriangular)
    (horth : C * C.transpose = 1) {i j : Fin n} (hij : i ≠ j) : C i j = 0 := by
  let : Invertible C := Matrix.invertibleOfIsUnitDet C (isUnit_det_of_right_inverse horth)
  have hinv := blockTriangular_inv_of_blockTriangular htri
  have ht : C.transpose.IsLowerTriangular := (inv_eq_right_inv horth) ▸ hinv
  rcases lt_or_gt_of_ne hij with h | h
  · exact htri h
  · exact ht h

/-- A positive lower triangular normalization of a real form is unique.
The row-action convention is A G Aᵀ = 1. No extra positive-definiteness hypothesis
is required once both normalizations have been supplied. -/
theorem Matrix.eq_of_lower_triangular_positive_normalizations
    {A B G : Matrix (Fin n) (Fin n) ℝ}
    (hAt : A.IsLowerTriangular) (hBt : B.IsLowerTriangular)
    (hAp : ∀ i, 0 < A i i) (hBp : ∀ i, 0 < B i i)
    (hA : A * G * A.transpose = 1) (hB : B * G * B.transpose = 1) : A = B := by
  have hdet : 0 < A.det := by
    rw [Matrix.det_of_isLowerTriangular A hAt]
    exact prod_pos fun i _ => hAp i
  let : Invertible A := Matrix.invertibleOfIsUnitDet A (isUnit_iff_ne_zero.mpr hdet.ne')
  let C := B * A⁻¹
  have hCt : C.IsLowerTriangular := hBt.mul (blockTriangular_inv_of_blockTriangular hAt)
  have hCA : C * A = B := by
    dsimp only [C]
    rw [mul_assoc, inv_mul_of_invertible, mul_one]
  have hCorth : C * C.transpose = 1 := by
    calc
      C * C.transpose = C * 1 * C.transpose := by rw [mul_one]
      _ = C * (A * G * A.transpose) * C.transpose := by rw [hA]
      _ = (C * A) * G * (C * A).transpose := by
        simp only [Matrix.transpose_mul, mul_assoc]
      _ = B * G * B.transpose := by rw [hCA]
      _ = 1 := hB
  let d : Fin n → ℝ := fun i => C i i
  have hCd : C = diagonal d := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp only [diagonal_apply_eq, d]
    · rw [diagonal_apply_ne _ hij]
      exact lower_triangular_orthogonal_off_diagonal hCt hCorth hij
  have hd (i : Fin n) : d i = 1 := by
    have hm := congrArg (fun T : Matrix (Fin n) (Fin n) ℝ => T i i) hCA
    rw [hCd, diagonal_mul] at hm
    have hp : 0 < d i := by
      have hprod : d i * A i i = B i i := hm
      nlinarith [hAp i, hBp i]
    have hs := congrArg (fun T : Matrix (Fin n) (Fin n) ℝ => T i i) hCorth
    rw [hCd, diagonal_transpose, diagonal_mul_diagonal] at hs
    simp only [diagonal_apply_eq, one_apply_eq] at hs
    nlinarith
  have hdOne : d = fun _ => 1 := funext hd
  have hC : C = 1 := by simpa only [hdOne, diagonal_one] using hCd
  simpa only [hC, one_mul] using hCA
