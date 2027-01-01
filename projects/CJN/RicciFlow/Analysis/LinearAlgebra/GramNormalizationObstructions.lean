/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.LinearAlgebra.OrderedMatrixProducts
import Mathlib.LinearAlgebra.Matrix.Notation

/-! Algebraic obstructions to changing matrix order or using rotations for Gram normalization. -/

noncomputable section
open Matrix
open scoped Matrix.Norms.Operator

namespace Matrix

/-- Orthogonal conjugation cannot turn a nonidentity Gram form into the identity. -/
theorem gram_eq_one_of_orthogonal_normalization {k : ℕ}
    {A G : Matrix (Fin k) (Fin k) ℝ}
    (hleft : Aᵀ * A = 1)
    (hnorm : A * G * Aᵀ = 1) : G = 1 := by
  have hh := congrArg (fun T => Aᵀ * T * A) hnorm
  simpa only [mul_assoc, ← mul_assoc Aᵀ A, hleft, one_mul, mul_one] using hh

end Matrix

namespace Matrix

/-- A concrete positive triangular example separates the two multiplication
orders. A small forward error can have arbitrarily large conjugate error. -/
theorem triangular_transition_order_example {m : ℝ} (hm : 0 < m) (t : ℝ) :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![m, 0; 0, 1]
    let B : Matrix (Fin 2) (Fin 2) ℝ := !![m, 0; t * m, 1]
    A.IsLowerTriangular ∧ B.IsLowerTriangular ∧
      (∀ i, 0 < A i i) ∧ (∀ i, 0 < B i i) ∧
      ‖B * A⁻¹ - 1‖ = |t| ∧ ‖A⁻¹ * B - 1‖ = |t * m| := by
  dsimp only
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![m, 0; 0, 1]
  have hi : A⁻¹ = !![m⁻¹, 0; 0, 1] := by
    apply inv_eq_right_inv
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, Matrix.mul_apply, Fin.sum_univ_two, hm.ne']
  change A.IsLowerTriangular ∧ _
  rw [hi]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    change i < j at hij
    fin_cases i <;> fin_cases j <;> simp_all [A]
  · intro i j hij
    change i < j at hij
    fin_cases i <;> fin_cases j <;> simp_all
  · intro i
    fin_cases i <;> simp [hm]
  · intro i
    fin_cases i <;> simp [hm]
  · have he : (!![m, 0; t * m, 1] : Matrix (Fin 2) (Fin 2) ℝ) *
        !![m⁻¹, 0; 0, 1] - 1 = !![0, 0; t, 0] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [hm.ne']
    rw [he, Matrix.linfty_opNorm_def]
    simp [Finset.univ_fin2, Real.norm_eq_abs]
  · have he : (!![m⁻¹, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) *
        !![m, 0; t * m, 1] - 1 = !![0, 0; t * m, 0] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [hm.ne']
    rw [he, Matrix.linfty_opNorm_def]
    simp [Finset.univ_fin2, Real.norm_eq_abs]

end Matrix
