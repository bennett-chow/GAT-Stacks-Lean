/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.LinearAlgebra.Quaternion.TetrahedralLinkFamilyAction
import RicciFlow.LinearAlgebra.Quaternion.RightCirclePhase
import RicciFlow.LinearAlgebra.Quaternion.RightCirclePowers
import RicciFlow.EtaSignature.QuaternionTorus

/-! # Positive torus forms with exponent 6n+1 for the cubic tetrahedral link -/

namespace RicciFlow.EtaSignature

open IndexTheory.SphericalCotangentDefect IndexTheory.TwoSidedChar
open BinaryTetrahedral.TetrahedralLinkFamily
open scoped Quaternion Matrix ComplexConjugate

private theorem sixth_root_real (γ : Circle) (h6 : γ ^ 6 = 1) (h2 : γ ^ 2 ≠ 1) :
    (γ : ℂ).re = 1 / 2 ∨ (γ : ℂ).re = -(1 / 2) := by
  have hz : (γ : ℂ) ≠ 0 := Circle.coe_ne_zero γ
  have h6c : (γ : ℂ) ^ 6 = 1 := by
    simpa only [Circle.coe_pow, Circle.coe_one] using congrArg (fun z : Circle => (z : ℂ)) h6
  have h2c : (γ : ℂ) ^ 2 - 1 ≠ 0 := by
    intro h
    apply h2
    apply Subtype.ext
    exact sub_eq_zero.mp h
  have hf : (((γ : ℂ) ^ 2 + γ + 1) * ((γ : ℂ) ^ 2 - γ + 1)) *
      ((γ : ℂ) ^ 2 - 1) = 0 := by
    calc
      _ = (γ : ℂ) ^ 6 - 1 := by ring
      _ = 0 := sub_eq_zero.mpr h6c
  have hi : ((γ : ℂ)⁻¹).re = (γ : ℂ).re := by
    rw [← Circle.coe_inv, Circle.coe_inv_eq_conj]
    rfl
  rcases mul_eq_zero.mp ((mul_eq_zero.mp hf).resolve_right h2c) with h | h
  · right
    have he : (γ : ℂ) + (γ : ℂ)⁻¹ = -1 := by
      field_simp
      linear_combination h
    have hr := congrArg Complex.re he
    simp only [Complex.add_re, Complex.neg_re, Complex.one_re, hi] at hr
    linarith
  · left
    have he : (γ : ℂ) + (γ : ℂ)⁻¹ = 1 := by
      field_simp
      linear_combination h
    have hr := congrArg Complex.re he
    simp only [Complex.add_re, Complex.one_re, hi] at hr
    linarith

private theorem exists_family_phase (n : ℕ) (α : Circle) (h18 : α ^ (18 * n) = 1)
    (h6 : α ^ (6 * n) ≠ 1)
    (r : ℝ) (hr : r = 1 / 2 ∨ r = -(1 / 2)) :
    ∃ β : Circle, (β : ℂ).re = r ∧ β ^ (6 * n + 2) = α ^ (6 * n) := by
  let γ := α ^ (3 * n)
  have hg6 : γ ^ 6 = 1 := by
    dsimp [γ]; rw [← pow_mul, show 3 * n * 6 = 18 * n by omega]; exact h18
  have hg2 : γ ^ 2 ≠ 1 := by
    dsimp [γ]; rw [← pow_mul, show 3 * n * 2 = 6 * n by omega]; exact h6
  have hg8 : γ ^ (6 * n + 2) = α ^ (6 * n) := by
    dsimp [γ]
    rw [← pow_mul]
    apply pow_eq_pow_of_modEq _ h18
    apply Nat.modEq_iff_dvd.mpr
    refine ⟨-(n : ℤ), ?_⟩
    push_cast
    ring
  have hneg8 : (-γ) ^ (6 * n + 2) = α ^ (6 * n) := by
    apply Subtype.ext
    have he : Even (6 * n + 2) := ⟨3 * n + 1, by omega⟩
    simpa only [Circle.coe_pow, Circle.coe_neg, he.neg_pow] using
      congrArg (fun z : Circle => (z : ℂ)) hg8
  rcases sixth_root_real γ hg6 hg2 with hγ | hγ <;> rcases hr with hr | hr
  · exact ⟨γ, hγ.trans hr.symm, hg8⟩
  · refine ⟨-γ, ?_, hneg8⟩
    simpa only [Circle.coe_neg, Complex.neg_re, hγ] using hr.symm
  · refine ⟨-γ, ?_, hneg8⟩
    simpa only [Circle.coe_neg, Complex.neg_re, hγ, neg_neg] using hr.symm
  · exact ⟨γ, hγ.trans hr.symm, hg8⟩

private theorem phase_family (n : ℕ) (α β : Circle)
    (h8 : β ^ (6 * n + 2) = α ^ (6 * n)) :
    (α * β⁻¹) ^ (6 * n + 1) = α * β := by
  apply mul_right_cancel (b := β ^ (6 * n + 1))
  calc
    (α * β⁻¹) ^ (6 * n + 1) * β ^ (6 * n + 1) = α ^ (6 * n + 1) := by
      simp [mul_pow, inv_pow, mul_assoc]
    _ = α * α ^ (6 * n) := by rw [pow_succ']
    _ = (α * β) * β ^ (6 * n + 1) := by
      rw [← h8, show 6 * n + 2 = (6 * n + 1) + 1 by omega, pow_succ']
      simp [mul_assoc]

variable (n : ℕ) [NeZero n] (hn : Odd n)

include hn

/-- Every actual raw cubic-linked matrix has a positive torus frame with exponent 6n+1. -/
theorem exists_tetrahedralLinkFamilyRaw_torusPower (g : subgroup n) :
    ∃ (z : Circle) (P : Matrix (Fin 4) (Fin 4) ℝ), Pᵀ * P = 1 ∧ P.det = 1 ∧
      standardMatrix (tetrahedralLinkFamilyRawAction n g).toLinearEquiv.toLinearMap =
        P * torusMatrix z (z ^ (6 * n + 1)) * Pᵀ := by
  let α := ZMod.toCircle g.val.1.toAdd
  have h18 : α ^ (18 * n) = 1 := by
    change ZMod.toCircle g.val.1.toAdd ^ (18 * n) = 1
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_self,
      zero_mul, AddChar.map_zero_eq_one]
  obtain ⟨β, P, hP, hdet, h8, hmat⟩ :
      ∃ (β : Circle) (P : Matrix (Fin 4) (Fin 4) ℝ),
        Pᵀ * P = 1 ∧ P.det = 1 ∧ β ^ (6 * n + 2) = α ^ (6 * n) ∧ ∀ a : ℍ,
          twoMat a (BinaryTetrahedral.representation g.val.2 : ℍ) =
            P * twoMat a (Quaternion.coeComplex (β : ℂ)) * Pᵀ := by
    by_cases hχ : BinaryTetrahedral.cubicCharacter g.val.2 = 1
    · obtain ⟨β, P, hP, hdet, hmat⟩ :=
        exists_pos_orthogonal_rightCircle (BinaryTetrahedral.representation g.val.2)
      have hu : (BinaryTetrahedral.representation g.val.2 : ℍ) ^ 4 = (1 : ℝ) := by
        change ↑(BinaryTetrahedral.representation g.val.2 ^ 4) = (1 : ℍ)
        rw [← map_pow, BinaryTetrahedral.pow_four_of_cubicCharacter_eq_one _ hχ, map_one]
        rfl
      have hβ : β ^ 4 = 1 := by
        apply Subtype.ext
        exact circle_pow_eq_real_of_right_normal _ β P hP (hmat 1) 4 1 hu
      have hα : α ^ (6 * n) = 1 := by
        change ZMod.toCircle g.val.1.toAdd ^ (6 * n) = 1
        rw [tetrahedralLinkFamily_left_six, hχ]
        exact AddChar.map_zero_eq_one _
      refine ⟨β, P, hP, hdet, ?_, hmat⟩
      rw [hα]
      obtain ⟨k, hk⟩ := hn
      rw [show 6 * n + 2 = 4 * (3 * k + 2) by omega, pow_mul, hβ, one_pow]
    · have h6 : α ^ (6 * n) ≠ 1 := by
        intro h
        apply hχ
        apply Multiplicative.toAdd.injective
        change (BinaryTetrahedral.cubicCharacter g.val.2).toAdd = 0
        apply ZMod.injective_toCircle
        rw [← tetrahedralLinkFamily_left_six]
        simpa only [AddChar.map_zero_eq_one] using h
      have hr : (BinaryTetrahedral.representation g.val.2 : ℍ).re = 1 / 2 ∨
          (BinaryTetrahedral.representation g.val.2 : ℍ).re = -(1 / 2) := by
        rw [BinaryTetrahedral.representation_coe]
        change ((g.val.2.val : ℍ[ℚ]).re : ℝ) = 1 / 2 ∨
          ((g.val.2.val : ℍ[ℚ]).re : ℝ) = -(1 / 2)
        rcases BinaryTetrahedral.re_eq_half_of_cubicCharacter_ne_one g.val.2 hχ with h | h
        · left; rw [h]; norm_num
        · right; rw [h]; norm_num
      obtain ⟨β, hr, h8⟩ := exists_family_phase n α h18 h6 _ hr
      obtain ⟨P, hP, hdet, hmat⟩ :=
        exists_pos_orthogonal_rightCircle_of_re (BinaryTetrahedral.representation g.val.2) β hr
      exact ⟨β, P, hP, hdet, h8, hmat⟩
  refine ⟨α * β⁻¹, P, hP, hdet, ?_⟩
  change standardMatrix
    (quaternionTwoSidedAction (cyclicRep (18 * n) g.val.1,
      BinaryTetrahedral.representation g.val.2)).toLinearEquiv.toLinearMap = _
  rw [standardMatrix_quaternionTwoSidedAction, hmat]
  change P * twoMat (Quaternion.coeComplex (α : ℂ)) (Quaternion.coeComplex (β : ℂ)) * Pᵀ = _
  rw [twoMat_coeCircle, phase_family n α β h8]

/-- The same positive torus form holds for the canonical effective quotient action. -/
theorem exists_tetrahedralLinkFamily_torusPower (g : Effective n) :
    ∃ (z : Circle) (P : Matrix (Fin 4) (Fin 4) ℝ), Pᵀ * P = 1 ∧ P.det = 1 ∧
      standardMatrix (tetrahedralLinkFamilyAction n g).toLinearEquiv.toLinearMap =
        P * torusMatrix z (z ^ (6 * n + 1)) * Pᵀ := by
  induction g using QuotientGroup.induction_on with
  | H g => exact exists_tetrahedralLinkFamilyRaw_torusPower n hn g

end RicciFlow.EtaSignature
