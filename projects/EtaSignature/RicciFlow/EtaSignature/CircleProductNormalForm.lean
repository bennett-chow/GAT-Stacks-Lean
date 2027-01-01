/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.LinearAlgebra.Quaternion.CircleProductAction
import RicciFlow.LinearAlgebra.Quaternion.RightCircleNormalForm
import RicciFlow.NumberTheory.ZMod.SignedChineseRemainder
import RicciFlow.EtaSignature.NormalForm

/-! # Positive torus normal forms with explicit CRT powers for mixed actions -/

namespace RicciFlow.EtaSignature

open IndexTheory.SphericalCotangentDefect IndexTheory.TwoSidedChar
open scoped Quaternion Matrix

private theorem twoMat_circle (α β : Circle) :
    twoMat (Quaternion.coeComplex (α : ℂ)) (Quaternion.coeComplex (β : ℂ)) =
      torusMatrix (α * β⁻¹) (α * β) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [twoMat, leftMulMatrix, rightConjMulMatrix, torusMatrix, Matrix.mul_apply,
      Fin.sum_univ_four, Complex.mul_re, Complex.mul_im] <;> ring

private theorem matrix_conj_pow (P T : Matrix (Fin 4) (Fin 4) ℝ)
    (hP : Pᵀ * P = 1) (n : ℕ) : (P * T * Pᵀ) ^ n = P * T ^ n * Pᵀ := by
  exact Units.conj_pow
    (⟨P, Pᵀ, mul_eq_one_comm.mp hP, hP⟩ : (Matrix (Fin 4) (Fin 4) ℝ)ˣ) T n

private theorem circle_period (u : unitary ℍ) (β : Circle)
    (P : Matrix (Fin 4) (Fin 4) ℝ) (hP : Pᵀ * P = 1)
    (hmat : ∀ a : ℍ, twoMat a (u : ℍ) =
      P * twoMat a (Quaternion.coeComplex (β : ℂ)) * Pᵀ)
    (n : ℕ) (hu : u ^ n = 1) : β ^ n = 1 := by
  have hpow (k : ℕ) : twoMat 1 (u : ℍ) ^ k = twoMat 1 ((u : ℍ) ^ k) := by
    induction k with
    | zero => simp [twoMat_one]
    | succ k ih => rw [pow_succ, ih, twoMat_mul, one_mul, pow_succ]
  have hunit : (u : ℍ) ^ n = 1 := by
    simpa using congrArg (fun a : unitary ℍ => (a : ℍ)) hu
  have hp : twoMat 1 (u : ℍ) ^ n = 1 := by rw [hpow, hunit, twoMat_one]
  have hm := hmat 1
  have hc : twoMat 1 (Quaternion.coeComplex (β : ℂ)) = torusMatrix β⁻¹ β := by
    simpa only [Circle.coe_one, Quaternion.coeComplex_one, one_mul] using twoMat_circle 1 β
  rw [hm, hc, matrix_conj_pow P _ hP, ← torusMatrix_pow] at hp
  have ht := congrArg (fun M => Pᵀ * M * P) hp
  simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Pᵀ P, hP, Matrix.one_mul,
    Matrix.mul_one] at ht
  exact ((torusMatrix_eq_one_iff _ _).mp ht).2

/-- Every element has an oriented torus normal form with the same explicit CRT
power. The frame preserves the specified left action and the actual right quaternion. -/
theorem exists_circleProduct_torusPower {G : Type*} [Group G] [Fintype G]
    (m : ℕ) [NeZero m] (π : G →* unitary ℍ)
    (hcop : m.Coprime (Fintype.card G)) (g : Multiplicative (ZMod m) × G) :
    ∃ (z : Circle) (P : Matrix (Fin 4) (Fin 4) ℝ), Pᵀ * P = 1 ∧ P.det = 1 ∧
      standardMatrix (circleProductAction m π g).toLinearEquiv.toLinearMap =
        P * torusMatrix z (z ^ ZMod.signedCrtExponent hcop) * Pᵀ := by
  obtain ⟨β, P, hP, hp, hmat⟩ := exists_pos_orthogonal_rightCircle (π g.2)
  let α := ZMod.toCircle g.1.toAdd
  have hα : α ^ m = 1 := by
    simp [α, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul]
  have hβ : β ^ Fintype.card G = 1 :=
    circle_period _ β P hP hmat _ (by rw [← map_pow, pow_card_eq_one, map_one])
  have hpower : (α * β⁻¹) ^ ZMod.signedCrtExponent hcop = α * β := by
    rw [mul_pow, ZMod.pow_signedCrtExponent_left hcop hα, inv_pow,
      ZMod.pow_signedCrtExponent_right hcop hβ, inv_inv]
  refine ⟨α * β⁻¹, P, hP, hp, ?_⟩
  change standardMatrix
    (quaternionTwoSidedAction (cyclicRep m g.1, π g.2)).toLinearEquiv.toLinearMap = _
  rw [standardMatrix_quaternionTwoSidedAction, hmat]
  change P * twoMat (Quaternion.coeComplex (α : ℂ)) (Quaternion.coeComplex (β : ℂ)) * Pᵀ = _
  rw [twoMat_circle, hpower]

end RicciFlow.EtaSignature
