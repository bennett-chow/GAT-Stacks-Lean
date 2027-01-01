/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.LinearAlgebra.Quaternion.OrientedNormalForm

/-! # Positive right quaternion frames with a prescribed complex phase -/

namespace IndexTheory.TwoSidedChar

open SphericalCotangentDefect SU2Character
open scoped Quaternion Matrix

/-- Quaternions with equal real part and norm have positively conjugate right
actions, in a frame preserving every left quaternion factor. -/
theorem exists_pos_orthogonal_right_of_re_normSq_eq (u v : ℍ)
    (hre : u.re = v.re) (hn : Quaternion.normSq u = Quaternion.normSq v) :
    ∃ P : Matrix (Fin 4) (Fin 4) ℝ,
      Pᵀ * P = 1 ∧ P.det = 1 ∧ ∀ a : ℍ,
      twoMat a u = P * twoMat a v * Pᵀ := by
  have hi : imNorm u = imNorm v := by
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).mp
    change imNorm u ^ 2 = imNorm v ^ 2
    rw [imNorm_sq, imNorm_sq]
    rw [Quaternion.normSq_def', Quaternion.normSq_def', hre] at hn
    linarith
  obtain ⟨b, hb, hbu⟩ := Quaternion.exists_unit_intertwiner_normal u
  obtain ⟨c, hc, hcv⟩ := Quaternion.exists_unit_intertwiner_normal v
  have hc0 : c ≠ 0 := by intro h; simp [h] at hc
  let w := c⁻¹ * b
  have hw : Quaternion.normSq w = 1 := by
    dsimp [w]
    rw [map_mul, map_inv₀, hb, hc, inv_one, one_mul]
  have hw0 : w ≠ 0 := by intro h; simp [h] at hw
  have hwu : w * u = v * w := by
    dsimp [w]
    rw [mul_assoc, hbu, hre, hi]
    calc
      _ = c⁻¹ * (((⟨v.re, imNorm v, 0, 0⟩ : ℍ) * c) * (c⁻¹ * b)) := by
        simp only [mul_assoc, mul_inv_cancel_left₀ hc0]
      _ = c⁻¹ * ((c * v) * (c⁻¹ * b)) := by rw [← hcv]
      _ = v * (c⁻¹ * b) := by
        rw [mul_assoc c v, inv_mul_cancel_left₀ hc0]
  have hwi : Quaternion.normSq w⁻¹ = 1 := by rw [map_inv₀, hw, inv_one]
  let P := twoMat 1 w⁻¹
  have hP : Pᵀ * P = 1 := twoMat_transpose_mul (by simp) hwi
  have hQ : twoMat 1 w * P = 1 := by
    rw [twoMat_mul, one_mul, mul_inv_cancel₀ hw0, twoMat_one]
  have ht : Pᵀ = twoMat 1 w := by
    calc Pᵀ = Pᵀ * (P * twoMat 1 w) := by
           rw [mul_eq_one_comm.mp hQ, Matrix.mul_one]
      _ = twoMat 1 w := by rw [← Matrix.mul_assoc, hP, Matrix.one_mul]
  refine ⟨P, hP, ?_, ?_⟩
  · dsimp [P, twoMat]
    rw [Matrix.det_mul, det_leftMulMatrix, det_rightConjMulMatrix, hwi]
    simp
  · intro a
    rw [ht]
    change twoMat a u = twoMat 1 w⁻¹ * twoMat a v * twoMat 1 w
    rw [twoMat_mul, twoMat_mul, one_mul, mul_one]
    congr 1
    rw [mul_assoc, ← hwu, ← mul_assoc, inv_mul_cancel₀ hw0, one_mul]

/-- Any unit complex phase with the correct real part gives a positive right
normal form; its imaginary sign is free to satisfy a specified linking relation. -/
theorem exists_pos_orthogonal_rightCircle_of_re (u : unitary ℍ) (β : Circle)
    (hre : (β : ℂ).re = (u : ℍ).re) :
    ∃ P : Matrix (Fin 4) (Fin 4) ℝ,
      Pᵀ * P = 1 ∧ P.det = 1 ∧ ∀ a : ℍ,
      twoMat a (u : ℍ) =
        P * twoMat a (Quaternion.coeComplex (β : ℂ)) * Pᵀ := by
  apply exists_pos_orthogonal_right_of_re_normSq_eq _ _ hre.symm
  rw [normSq_eq_one_of_mem_unitary u.property]
  have hb := Circle.norm_coe β
  have hs : Complex.normSq (β : ℂ) = 1 := by
    rw [← Complex.sq_norm, hb, one_pow]
  simpa [Quaternion.normSq_def', Complex.normSq_apply, pow_two] using hs.symm

end IndexTheory.TwoSidedChar
