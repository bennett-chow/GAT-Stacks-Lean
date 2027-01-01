import Continuation.SignatureCurvatureAlgebra.SignatureTrace4
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Matrix.Normed

/-! # Curvature blocks in normalized Hodge bases

The basis order is self-dual (01+23,02-13,03+12)/sqrt(2), followed
by anti-self-dual (01-23,02+13,03-12)/sqrt(2). These are algebraic
curvature blocks; the geometric differential-operator comparison is separate.
-/
noncomputable section
open scoped BigOperators Matrix
namespace IndexTheory.CurvatureCoordinates4

private def hodgeBasisNumerator : Matrix (Fin 6) (Fin 6) ℝ :=
  !![1,0,0,1,0,0; 0,1,0,0,1,0; 0,0,1,0,0,1;
     0,0,1,0,0,-1; 0,-1,0,0,1,0; 1,0,0,-1,0,0]

/-- Columns are the normalized positive and negative Hodge eigenvectors. -/
def hodgeBasisMatrix : Matrix (Fin 6) (Fin 6) ℝ :=
  fun i j => (Real.sqrt 2 / 2) * hodgeBasisNumerator i j

/-- The new wedge basis is orthonormal for the exterior metric. -/
theorem hodgeBasisMatrix_transpose_mul : hodgeBasisMatrix.transpose * hodgeBasisMatrix = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hodgeBasisMatrix, hodgeBasisNumerator, Matrix.mul_apply, Fin.sum_univ_succ] <;>
    ring_nf <;> norm_num [Real.sq_sqrt]

theorem hodgeBasisMatrix_mul_transpose : hodgeBasisMatrix * hodgeBasisMatrix.transpose = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hodgeBasisMatrix, hodgeBasisNumerator, Matrix.mul_apply, Fin.sum_univ_succ] <;>
    ring_nf <;> norm_num [Real.sq_sqrt]

/-- The same basis diagonalizes the canonical complementary-pair star matrix. -/
theorem hodgeBasisMatrix_star :
    hodgeStarMatrix * hodgeBasisMatrix =
      hodgeBasisMatrix * Matrix.diagonal ![1,1,1,-1,-1,-1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hodgeBasisMatrix, hodgeBasisNumerator, hodgeStarMatrix,
      Matrix.mul_apply, Fin.sum_univ_succ]

/-- The curvature operator expressed in the normalized Hodge basis. -/
def hodgeCurvatureMatrix (c : Coefficients) : Matrix (Fin 6) (Fin 6) ℝ :=
  hodgeBasisMatrix.transpose * matrix c * hodgeBasisMatrix

private theorem hodgeBasis_conj_eq (A : Matrix (Fin 6) (Fin 6) ℝ) :
    hodgeBasisMatrix.transpose * A * hodgeBasisMatrix =
      fun i j => (hodgeBasisNumerator.transpose * A * hodgeBasisNumerator) i j / 2 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, hodgeBasisMatrix]
  simp_rw [Finset.sum_mul]
  simp_rw [show ∀ a b d : ℝ,
      (Real.sqrt 2 / 2 * a * b) * (Real.sqrt 2 / 2 * d) = a * b * d / 2 by
        intro a b d
        have h : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        calc
          _ = (Real.sqrt 2) ^ 2 * (a * b * d) / 4 := by ring
          _ = _ := by rw [h]; ring]
  simp_rw [Finset.sum_div]

private theorem hodgeCurvatureMatrix_eq (c : Coefficients) :
    hodgeCurvatureMatrix c =
      fun i j => (hodgeBasisNumerator.transpose * matrix c * hodgeBasisNumerator) i j / 2 :=
  hodgeBasis_conj_eq (matrix c)

/-- Positive Hodge curvature block, in its normalized orthonormal basis. -/
def selfDualCurvatureBlock (c : Coefficients) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => hodgeCurvatureMatrix c (i.castAdd 3) (j.castAdd 3)

/-- Negative Hodge curvature block, in its normalized orthonormal basis. -/
def antiSelfDualCurvatureBlock (c : Coefficients) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => hodgeCurvatureMatrix c (i.natAdd 3) (j.natAdd 3)

/-- Algebraic positive Weyl block: the trace-free positive curvature block. -/
def selfDualWeylBlock (c : Coefficients) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => selfDualCurvatureBlock c i j - scalar c / 12 * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j

/-- Algebraic negative Weyl block: the trace-free negative curvature block. -/
def antiSelfDualWeylBlock (c : Coefficients) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => antiSelfDualCurvatureBlock c i j - scalar c / 12 * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j

theorem trace_selfDualCurvatureBlock (c : Coefficients) :
    Matrix.trace (selfDualCurvatureBlock c) = scalar c / 4 := by
  simp only [selfDualCurvatureBlock, hodgeCurvatureMatrix_eq, Matrix.trace, Matrix.diag,
    Matrix.mul_apply, Matrix.transpose_apply]
  simp [hodgeBasisNumerator, matrix, scalar, Fin.sum_univ_succ]
  ring

theorem trace_antiSelfDualCurvatureBlock (c : Coefficients) :
    Matrix.trace (antiSelfDualCurvatureBlock c) = scalar c / 4 := by
  simp only [antiSelfDualCurvatureBlock, hodgeCurvatureMatrix_eq, Matrix.trace, Matrix.diag,
    Matrix.mul_apply, Matrix.transpose_apply]
  simp [hodgeBasisNumerator, matrix, scalar, Fin.sum_univ_succ]
  ring

theorem selfDualWeylBlock_isSymm (c : Coefficients) :
    (selfDualWeylBlock c).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [selfDualWeylBlock, selfDualCurvatureBlock, hodgeCurvatureMatrix_eq,
      Matrix.mul_apply, Matrix.transpose_apply] <;>
    simp [hodgeBasisNumerator, matrix, Fin.sum_univ_succ] <;> ring

theorem antiSelfDualWeylBlock_isSymm (c : Coefficients) :
    (antiSelfDualWeylBlock c).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [antiSelfDualWeylBlock, antiSelfDualCurvatureBlock, hodgeCurvatureMatrix_eq,
      Matrix.mul_apply, Matrix.transpose_apply] <;>
    simp [hodgeBasisNumerator, matrix, Fin.sum_univ_succ] <;> ring

theorem trace_selfDualWeylBlock (c : Coefficients) :
    Matrix.trace (selfDualWeylBlock c) = 0 := by
  have h := trace_selfDualCurvatureBlock c
  simp [Matrix.trace, Matrix.diag, Fin.sum_univ_succ] at h
  simp [selfDualWeylBlock, Matrix.trace, Matrix.diag, Fin.sum_univ_succ]
  linarith

theorem trace_antiSelfDualWeylBlock (c : Coefficients) :
    Matrix.trace (antiSelfDualWeylBlock c) = 0 := by
  have h := trace_antiSelfDualCurvatureBlock c
  simp [Matrix.trace, Matrix.diag, Fin.sum_univ_succ] at h
  simp [antiSelfDualWeylBlock, Matrix.trace, Matrix.diag, Fin.sum_univ_succ]
  linarith

theorem trace_hodgeStar_matrix_sq_eq_weyl_sum (c : Coefficients) :
    Matrix.trace (hodgeStarMatrix * (matrix c * matrix c)) =
      (∑ i : Fin 3, ∑ j : Fin 3, selfDualWeylBlock c i j ^ 2) -
      (∑ i : Fin 3, ∑ j : Fin 3, antiSelfDualWeylBlock c i j ^ 2) := by
  simp only [selfDualWeylBlock, antiSelfDualWeylBlock, selfDualCurvatureBlock,
    antiSelfDualCurvatureBlock, hodgeCurvatureMatrix_eq, Matrix.trace, Matrix.diag,
    Matrix.mul_apply, Matrix.transpose_apply]
  simp [hodgeBasisNumerator, hodgeStarMatrix, matrix, scalar, Fin.sum_univ_succ]
  ring

open scoped Matrix.Norms.Frobenius in
private theorem matrix_frobenius_norm_sq {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) : ‖A‖ ^ 2 = ∑ i, ∑ j, A i j ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt]
  · simp [Real.norm_eq_abs, sq_abs]
  · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Real.rpow_nonneg (norm_nonneg _) _

open scoped Matrix.Norms.Frobenius in
/-- Signature curvature is the difference of the Hilbert–Schmidt squared norms
of the two trace-free Hodge blocks. This uses the Frobenius, not operator, norm. -/
theorem trace_hodgeStar_matrix_sq_eq_weyl_norm (c : Coefficients) :
    Matrix.trace (hodgeStarMatrix * (matrix c * matrix c)) =
      ‖selfDualWeylBlock c‖ ^ 2 - ‖antiSelfDualWeylBlock c‖ ^ 2 := by
  rw [matrix_frobenius_norm_sq, matrix_frobenius_norm_sq,
    trace_hodgeStar_matrix_sq_eq_weyl_sum]

/-- Algebraic Weyl operator, subtracting the Ricci and scalar traces from curvature. -/
def weylMatrix (c : Coefficients) : Matrix (Fin 6) (Fin 6) ℝ :=
  fun i j => matrix c i j + twoFormActionMatrix (ricciMatrix c) i j / 2 +
    scalar c / 6 * (1 : Matrix (Fin 6) (Fin 6) ℝ) i j

/-- The heat-sign potential is twice Weyl minus one third of scalar curvature.
This is an algebraic identity; identification with the differential Laplacian is separate. -/
theorem negativeWeitzenbockMatrix_eq_weyl (c : Coefficients) :
    negativeWeitzenbockMatrix c = (2 : ℝ) • weylMatrix c - (scalar c / 3) • 1 := by
  ext i j
  change 2 * matrix c i j + twoFormActionMatrix (ricciMatrix c) i j =
    2 * weylMatrix c i j - scalar c / 3 * (1 : Matrix (Fin 6) (Fin 6) ℝ) i j
  unfold weylMatrix
  ring

private theorem hodgeBasis_conj_weylMatrix_pos (c : Coefficients) (i j : Fin 3) :
    (hodgeBasisMatrix.transpose * weylMatrix c * hodgeBasisMatrix)
      (i.castAdd 3) (j.castAdd 3) = selfDualWeylBlock c i j := by
  rw [hodgeBasis_conj_eq]
  fin_cases i <;> fin_cases j <;>
    simp only [selfDualWeylBlock, selfDualCurvatureBlock, hodgeCurvatureMatrix_eq,
      Matrix.mul_apply, Matrix.transpose_apply] <;>
    simp [hodgeBasisNumerator, weylMatrix, matrix, twoFormActionMatrix,
      ricciMatrix_eq, scalar, Fin.sum_univ_succ] <;> ring

private theorem hodgeBasis_conj_weylMatrix_neg (c : Coefficients) (i j : Fin 3) :
    (hodgeBasisMatrix.transpose * weylMatrix c * hodgeBasisMatrix)
      (i.natAdd 3) (j.natAdd 3) = antiSelfDualWeylBlock c i j := by
  rw [hodgeBasis_conj_eq]
  fin_cases i <;> fin_cases j <;>
    simp only [antiSelfDualWeylBlock, antiSelfDualCurvatureBlock, hodgeCurvatureMatrix_eq,
      Matrix.mul_apply, Matrix.transpose_apply] <;>
    simp [hodgeBasisNumerator, weylMatrix, matrix, twoFormActionMatrix,
      ricciMatrix_eq, scalar, Fin.sum_univ_succ] <;> ring

private theorem hodgeBasis_conj_weylMatrix_pos_neg (c : Coefficients) (i j : Fin 3) :
    (hodgeBasisMatrix.transpose * weylMatrix c * hodgeBasisMatrix)
      (i.castAdd 3) (j.natAdd 3) = 0 := by
  rw [hodgeBasis_conj_eq]
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Matrix.transpose_apply] <;>
    simp [hodgeBasisNumerator, weylMatrix, matrix, twoFormActionMatrix,
      ricciMatrix_eq, scalar, Fin.sum_univ_succ] <;> ring

private theorem hodgeBasis_conj_weylMatrix_neg_pos (c : Coefficients) (i j : Fin 3) :
    (hodgeBasisMatrix.transpose * weylMatrix c * hodgeBasisMatrix)
      (i.natAdd 3) (j.castAdd 3) = 0 := by
  rw [hodgeBasis_conj_eq]
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Matrix.transpose_apply] <;>
    simp [hodgeBasisNumerator, weylMatrix, matrix, twoFormActionMatrix,
      ricciMatrix_eq, scalar, Fin.sum_univ_succ] <;> ring

/-- Weyl preserves both Hodge eigenspaces, with precisely the trace-free blocks. -/
theorem hodgeBasis_conj_weylMatrix (c : Coefficients) :
    hodgeBasisMatrix.transpose * weylMatrix c * hodgeBasisMatrix =
      (Matrix.fromBlocks (selfDualWeylBlock c) 0 0 (antiSelfDualWeylBlock c)).submatrix
        (finSumFinEquiv.symm) (finSumFinEquiv.symm) := by
  ext i j
  obtain ⟨i, rfl⟩ := (finSumFinEquiv (m := 3) (n := 3)).surjective i
  obtain ⟨j, rfl⟩ := (finSumFinEquiv (m := 3) (n := 3)).surjective j
  simp only [Matrix.submatrix_apply, Equiv.symm_apply_apply]
  cases i with
  | inl i => cases j with
    | inl j => exact hodgeBasis_conj_weylMatrix_pos c i j
    | inr j => exact hodgeBasis_conj_weylMatrix_pos_neg c i j
  | inr i => cases j with
    | inl j => exact hodgeBasis_conj_weylMatrix_neg_pos c i j
    | inr j => exact hodgeBasis_conj_weylMatrix_neg c i j

end IndexTheory.CurvatureCoordinates4
end
