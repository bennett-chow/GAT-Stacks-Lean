/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.LinearAlgebra.Quaternion.RightCircleNormalForm

/-! # Scalar powers in an orthogonal right-circle normal form -/

namespace IndexTheory.TwoSidedChar

open SphericalCotangentDefect
open scoped Quaternion Matrix

private theorem twoMat_one_pow (u : ℍ) (k : ℕ) :
    twoMat 1 u ^ k = twoMat 1 (u ^ k) := by
  induction k with
  | zero => simp [twoMat_one]
  | succ k ih => rw [pow_succ, ih, twoMat_mul, one_mul, pow_succ]

private theorem twoMat_one_real (r : ℝ) :
    twoMat 1 (r : ℍ) = r • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
  rw [twoMat, leftMulMatrix_one, Matrix.one_mul]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rightConjMulMatrix]

/-- A scalar power of the original quaternion remains the same scalar power
in any orthogonal right-circle normal form. -/
theorem circle_pow_eq_real_of_right_normal (u : ℍ) (β : Circle)
    (P : Matrix (Fin 4) (Fin 4) ℝ) (hP : Pᵀ * P = 1)
    (hmat : twoMat 1 u = P * twoMat 1 (Quaternion.coeComplex (β : ℂ)) * Pᵀ)
    (k : ℕ) (r : ℝ) (hu : u ^ k = r) : (β : ℂ) ^ k = r := by
  have hp := congrArg (fun M => M ^ k) hmat
  rw [twoMat_one_pow, hu, twoMat_one_real] at hp
  have hc : (P * twoMat 1 (Quaternion.coeComplex (β : ℂ)) * Pᵀ) ^ k =
      P * twoMat 1 (Quaternion.coeComplex (β : ℂ)) ^ k * Pᵀ :=
    Units.conj_pow
      (⟨P, Pᵀ, mul_eq_one_comm.mp hP, hP⟩ : (Matrix (Fin 4) (Fin 4) ℝ)ˣ) _ k
  rw [hc, twoMat_one_pow] at hp
  have he := congrArg (fun M => Pᵀ * M * P) hp
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.mul_assoc,
    ← Matrix.mul_assoc Pᵀ P, hP, Matrix.one_mul] at he
  change r • (1 : Matrix (Fin 4) (Fin 4) ℝ) =
    twoMat 1 (Quaternion.ofComplex (β : ℂ) ^ k) at he
  rw [← map_pow] at he
  have hr := congrArg (fun M => M 0 0) he
  have hi := congrArg (fun M => M 0 1) he
  apply Complex.ext
  · simpa [twoMat, leftMulMatrix_one, rightConjMulMatrix] using hr.symm
  · simpa [twoMat, leftMulMatrix_one, rightConjMulMatrix] using hi.symm

end IndexTheory.TwoSidedChar
