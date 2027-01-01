/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.LinearAlgebra.Quaternion.RightCirclePowers
import RicciFlow.LinearAlgebra.Quaternion.ParityLinkedAction
import RicciFlow.GroupTheory.Quaternion.ParityLink
import RicciFlow.NumberTheory.ZMod.LinkedChineseRemainder
import RicciFlow.EtaSignature.NormalForm

/-! # Positive torus normal forms for actual parity-linked actions -/

namespace RicciFlow.EtaSignature

open IndexTheory.SphericalCotangentDefect IndexTheory.TwoSidedChar
open scoped Quaternion Matrix

/-- Rotation fibers have the plus/minus CRT phase relation. -/
private theorem rotation_phase {m n : ℕ} [NeZero n] (hcop : (4 * m).Coprime n)
    (α β : Circle) (hα : α ^ (2 * m) = 1) (hβ : β ^ (2 * n) = 1) :
    (α * β⁻¹) ^ ZMod.linkedCrtExponent hcop = α * β := by
  have ha : α ^ ZMod.linkedCrtExponent hcop = α := by
    simpa only [pow_one] using
      pow_eq_pow_of_modEq (ZMod.linkedCrtExponent_mod_half_left hcop) hα
  have hb : β ^ ZMod.linkedCrtExponent hcop = β⁻¹ := by
    have hp := pow_eq_pow_of_modEq
      (ZMod.linkedCrtExponent_succ_mod_twice_right hcop) hβ
    rw [pow_succ, pow_zero] at hp
    exact eq_inv_of_mul_eq_one_left hp
  rw [mul_pow, ha, inv_pow, hb, inv_inv]

/-- Off-circle fibers have two simultaneous minus signs, which cancel. -/
private theorem off_phase {m n : ℕ} (hcop : (4 * m).Coprime n) (hm : Even m)
    (α β : Circle) (hα : α ^ (2 * m) = -1) (hβ : β ^ 2 = -1) :
    (α * β⁻¹) ^ ZMod.linkedCrtExponent hcop = α * β := by
  have ha4 : α ^ (4 * m) = 1 := by
    rw [show 4 * m = (2 * m) * 2 by omega, pow_mul, hα]
    simp
  have hb4 : β ^ 4 = 1 := by
    rw [show 4 = 2 * 2 from rfl, pow_mul, hβ]
    simp
  have ha : α ^ ZMod.linkedCrtExponent hcop = α ^ (2 * m + 1) :=
    pow_eq_pow_of_modEq (ZMod.linkedCrtExponent_mod_left hcop) ha4
  have hb : β ^ ZMod.linkedCrtExponent hcop = β := by
    simpa only [pow_one] using
      pow_eq_pow_of_modEq (ZMod.linkedCrtExponent_mod_four hcop hm) hb4
  rw [mul_pow, ha, inv_pow, hb, pow_succ, hα, ← hβ]
  simp [pow_two, mul_assoc, mul_comm]

/-- Conversion of a real quaternion power to the actual complex phase. -/
private theorem complex_power_real (α : Circle) (k : ℕ) (r : ℝ)
    (h : (Quaternion.coeComplex (α : ℂ)) ^ k = (r : ℍ)) :
    (α : ℂ) ^ k = r := by
  change Quaternion.ofComplex (α : ℂ) ^ k = _ at h
  rw [← map_pow] at h
  apply Complex.ext
  · simpa using congrArg (fun q : ℍ => q.re) h
  · simpa using congrArg (fun q : ℍ => q.imI) h

/-- The actual two-sided matrix fixes the displayed phase ordering. -/
private theorem twoMat_circle (α β : Circle) :
    twoMat (Quaternion.coeComplex (α : ℂ)) (Quaternion.coeComplex (β : ℂ)) =
      torusMatrix (α * β⁻¹) (α * β) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [twoMat, leftMulMatrix, rightConjMulMatrix, torusMatrix, Matrix.mul_apply,
      Fin.sum_univ_four, Complex.mul_re, Complex.mul_im] <;> ring

/-- Every actual raw linked matrix has a positive frame with the fixed CRT power. -/
theorem exists_parityLinkedRaw_torusPower (m n : ℕ) [NeZero m] [NeZero n]
    (hm : Even m) (hcop : (4 * m).Coprime n)
    (g : QuaternionGroup.ParityLink.subgroup m n) :
    ∃ (z : Circle) (P : Matrix (Fin 4) (Fin 4) ℝ), Pᵀ * P = 1 ∧ P.det = 1 ∧
      standardMatrix (parityLinkedRawAction m n g).toLinearEquiv.toLinearMap =
        P * torusMatrix z (z ^ ZMod.linkedCrtExponent hcop) * Pᵀ := by
  obtain ⟨β, P, hP, hp, hmat⟩ :=
    exists_pos_orthogonal_rightCircle (binaryDihedralRep n g.val.2)
  let α := ZMod.toCircle g.val.1.toAdd
  have hl := parityLinked_left_half m n g
  have hpower : (α * β⁻¹) ^ ZMod.linkedCrtExponent hcop = α * β := by
    cases hb : g.val.2 with
    | a k =>
      rw [hb] at hl
      have ha : α ^ (2 * m) = 1 := by
        apply Subtype.ext
        exact complex_power_real α (2 * m) 1 hl
      have hu : (binaryDihedralRep n g.val.2 : ℍ) ^ (2 * n) = (1 : ℝ) := by
        rw [hb]
        exact congrArg (fun u : unitary ℍ => (u : ℍ)) (binaryDihedralRep_a_period n k)
      have hb : β ^ (2 * n) = 1 := by
        apply Subtype.ext
        exact circle_pow_eq_real_of_right_normal _ β P hP (hmat 1) (2 * n) 1 hu
      exact rotation_phase hcop α β ha hb
    | xa k =>
      rw [hb] at hl
      change (Quaternion.coeComplex (α : ℂ)) ^ (2 * m) = -1 at hl
      have ha : α ^ (2 * m) = -1 := by
        apply Subtype.ext
        simpa using complex_power_real α (2 * m) (-1) (by simpa using hl)
      have hu : (binaryDihedralRep n g.val.2 : ℍ) ^ 2 = (-1 : ℝ) := by
        rw [hb]
        simpa using binaryDihedralRep_xa_sq n k
      have hb : β ^ 2 = -1 := by
        apply Subtype.ext
        simpa using circle_pow_eq_real_of_right_normal _ β P hP (hmat 1) 2 (-1) hu
      exact off_phase hcop hm α β ha hb
  refine ⟨α * β⁻¹, P, hP, hp, ?_⟩
  change standardMatrix
    (quaternionTwoSidedAction (cyclicRep (4 * m) g.val.1,
      binaryDihedralRep n g.val.2)).toLinearEquiv.toLinearMap = _
  rw [standardMatrix_quaternionTwoSidedAction, hmat]
  change P * twoMat (Quaternion.coeComplex (α : ℂ)) (Quaternion.coeComplex (β : ℂ)) * Pᵀ = _
  rw [twoMat_circle, hpower]

/-- The same fixed exponent and positive frame descend to the actual effective quotient. -/
theorem exists_parityLinked_torusPower (m n : ℕ) [NeZero m] [NeZero n]
    (hm : Even m) (hcop : (4 * m).Coprime n)
    (g : QuaternionGroup.ParityLink.Effective m n) :
    ∃ (z : Circle) (P : Matrix (Fin 4) (Fin 4) ℝ), Pᵀ * P = 1 ∧ P.det = 1 ∧
      standardMatrix (parityLinkedAction m n g).toLinearEquiv.toLinearMap =
        P * torusMatrix z (z ^ ZMod.linkedCrtExponent hcop) * Pᵀ := by
  induction g using QuotientGroup.induction_on with
  | H g => exact exists_parityLinkedRaw_torusPower m n hm hcop g

end RicciFlow.EtaSignature
