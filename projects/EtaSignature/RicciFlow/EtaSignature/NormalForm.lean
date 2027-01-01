/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.LinearAlgebra.Quaternion.OrientedNormalForm
import RicciFlow.EtaSignature.LensAction

/-! # Oriented torus normal forms for arbitrary real rotations -/

namespace RicciFlow.EtaSignature

open IndexTheory.SphericalCotangentDefect IndexTheory.TwoSidedChar
open scoped Matrix

local notation "E4" => EuclideanSpace ℝ (Fin 4)

@[simp] theorem torusMatrix_one : torusMatrix 1 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [torusMatrix]

theorem torusMatrix_mul (z w z' w' : Circle) :
    torusMatrix (z * z') (w * w') = torusMatrix z w * torusMatrix z' w' := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [torusMatrix, Matrix.mul_apply, Fin.sum_univ_four, Complex.mul_re, Complex.mul_im]
      <;> ring

theorem torusMatrix_pow (z w : Circle) (n : ℕ) :
    torusMatrix (z ^ n) (w ^ n) = torusMatrix z w ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ, torusMatrix_mul, ih, pow_succ]

@[simp] theorem torusMatrix_eq_one_iff (z w : Circle) :
    torusMatrix z w = 1 ↔ z = 1 ∧ w = 1 := by
  constructor
  · intro h
    constructor
    · apply Subtype.ext
      apply Complex.ext
      · simpa [torusMatrix] using congrArg (fun M => M 0 0) h
      · simpa [torusMatrix] using congrArg (fun M => M 1 0) h
    · apply Subtype.ext
      apply Complex.ext
      · simpa [torusMatrix] using congrArg (fun M => M 2 2) h
      · simpa [torusMatrix] using congrArg (fun M => M 3 2) h
  · rintro ⟨rfl, rfl⟩
    exact torusMatrix_one

private theorem twoMat_circle_eq_torusMatrix (α β : Circle) :
    twoMat ⟨(α : ℂ).re, (α : ℂ).im, 0, 0⟩ ⟨(β : ℂ).re, (β : ℂ).im, 0, 0⟩ =
      torusMatrix (α * β⁻¹) (α * β) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [twoMat, leftMulMatrix, rightConjMulMatrix, torusMatrix, Matrix.mul_apply,
      Fin.sum_univ_four, Complex.mul_re, Complex.mul_im] <;> ring

/-- A determinant-one real isometry has two ordered circle weights in a positive frame. -/
theorem exists_pos_orthogonal_torus (R : E4 ≃ₗᵢ[ℝ] E4)
    (hdet : LinearMap.det R.toLinearEquiv.toLinearMap = 1) :
    ∃ (z w : Circle) (P : Matrix (Fin 4) (Fin 4) ℝ),
      Pᵀ * P = 1 ∧ P.det = 1 ∧
      standardMatrix R.toLinearEquiv.toLinearMap = P * torusMatrix z w * Pᵀ := by
  obtain ⟨α, β, P, hP, hp, hR⟩ := exists_pos_orthogonal_twoCircle R hdet
  exact ⟨α * β⁻¹, α * β, P, hP, hp, by rwa [twoMat_circle_eq_torusMatrix] at hR⟩

end RicciFlow.EtaSignature
