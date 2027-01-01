import TauCeti.LowDimTopology.Plumbing.E8
import Mathlib.LinearAlgebra.Matrix.Cartan.Basic

/-! The original negative-framed plumbing matrix in the standard integral Cartan numbering. -/
noncomputable section
open Matrix TauCeti
namespace Smoothability.EightPlumbing

/-- Translate from the chain 0...6 with extra vertex 7 at 2 into mathlib's Cartan numbering. -/
def cartanNumbering : Fin 8 ≃ Fin 8 where
  toFun := ![0, 2, 3, 4, 5, 6, 7, 1]
  invFun := ![0, 7, 1, 2, 3, 4, 5, 6]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

theorem intersectionMatrix_eq_neg_cartan :
    e8Plumbing.intersectionMatrix =
      -((CartanMatrix.E 8).submatrix cartanNumbering cartanNumbering) := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- The determinant of the actual labeled integer matrix is +1. -/
theorem intersectionMatrix_det : e8Plumbing.intersectionMatrix.det = 1 := by
  rw [intersectionMatrix_eq_neg_cartan, Matrix.det_neg, Matrix.det_submatrix_equiv_self,
    CartanMatrix.E₈_det]
  norm_num

end Smoothability.EightPlumbing
