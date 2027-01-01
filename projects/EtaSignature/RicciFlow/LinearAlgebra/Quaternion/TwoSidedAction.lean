/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import IndexTheory.Algebra.TwoSidedCharacter
import Mathlib.GroupTheory.NoncommCoprod

/-! # Two-sided unit quaternion actions and coprime freeness -/

namespace IndexTheory.SphericalCotangentDefect

open scoped Quaternion
open IndexTheory.TwoSidedChar

local notation "E4" => EuclideanSpace ℝ (Fin 4)

/-- Left and right unit quaternion multiplication commute. -/
theorem quaternionLeftAction_commute_right (u v : unitary ℍ) :
    Commute (quaternionLeftAction u) (quaternionRightAction v) := by
  ext x : 1
  change Quaternion.linearIsometryEquivTuple
    ((u : ℍ) * (Quaternion.linearIsometryEquivTuple.symm x * star (v : ℍ))) =
    Quaternion.linearIsometryEquivTuple
      (((u : ℍ) * Quaternion.linearIsometryEquivTuple.symm x) * star (v : ℍ))
  rw [mul_assoc]

/-- The actual action of a pair is `x ↦ u * x * star v`. -/
noncomputable def quaternionTwoSidedAction :
    unitary ℍ × unitary ℍ →* (E4 ≃ₗᵢ[ℝ] E4) :=
  quaternionLeftAction.noncommCoprod quaternionRightAction quaternionLeftAction_commute_right

@[simp] theorem quaternionTwoSidedAction_apply (u v : unitary ℍ) (x : E4) :
    quaternionTwoSidedAction (u, v) x = Quaternion.linearIsometryEquivTuple
      ((u : ℍ) * Quaternion.linearIsometryEquivTuple.symm x * star (v : ℍ)) := by
  change Quaternion.linearIsometryEquivTuple
    ((u : ℍ) * (Quaternion.linearIsometryEquivTuple.symm x * star (v : ℍ))) = _
  rw [mul_assoc]

@[simp] theorem quaternionTwoSidedAction_one_right (u : unitary ℍ) :
    quaternionTwoSidedAction (u, 1) = quaternionLeftAction u := by
  change quaternionLeftAction u * quaternionRightAction 1 = _
  rw [map_one, mul_one]

@[simp] theorem quaternionTwoSidedAction_one_left (v : unitary ℍ) :
    quaternionTwoSidedAction (1, v) = quaternionRightAction v := by
  change quaternionLeftAction 1 * quaternionRightAction v = _
  rw [map_one, one_mul]

/-- The standard matrix fixes the represented two-sided action, including its orientation. -/
theorem standardMatrix_quaternionTwoSidedAction (u v : unitary ℍ) :
    standardMatrix (quaternionTwoSidedAction (u, v)).toLinearEquiv.toLinearMap =
      twoMat (u : ℍ) (v : ℍ) := by
  change standardMatrix ((quaternionLeftAction u).toLinearEquiv.toLinearMap *
    (quaternionRightAction v).toLinearEquiv.toLinearMap) = _
  calc
    _ = standardMatrix (quaternionLeftAction u).toLinearEquiv.toLinearMap *
        standardMatrix (quaternionRightAction v).toLinearEquiv.toLinearMap :=
      LinearMap.toMatrix_mul _ _ _
    _ = _ := by rw [standardMatrix_quaternionLeftAction, standardMatrix_quaternionRightAction]; rfl

/-- Two-sided quaternion multiplication preserves the positive standard orientation. -/
theorem det_quaternionTwoSidedAction (uv : unitary ℍ × unitary ℍ) :
    LinearMap.det (quaternionTwoSidedAction uv).toLinearEquiv.toLinearMap = 1 := by
  rw [← det_standardMatrix, standardMatrix_quaternionTwoSidedAction]
  simp only [twoMat, Matrix.det_mul, det_leftMulMatrix, det_rightConjMulMatrix,
    normSq_eq_one_of_mem_unitary uv.1.property, normSq_eq_one_of_mem_unitary uv.2.property,
    one_pow, mul_one]

/-- Coprime periods exclude every nontrivial two-sided fixed point away from zero. -/
theorem eq_one_of_twoSided_fixed_of_coprime (u v : unitary ℍ) {m n : ℕ}
    (hcop : m.Coprime n) (hu : u ^ m = 1) (hv : v ^ n = 1)
    {x : E4} (hx : x ≠ 0) (hfix : quaternionTwoSidedAction (u, v) x = x) :
    u = 1 ∧ v = 1 := by
  let y := Quaternion.linearIsometryEquivTuple.symm x
  have hy : y ≠ 0 := by
    intro h
    apply hx
    apply Quaternion.linearIsometryEquivTuple.symm.injective
    simpa only [map_zero] using h
  have hxy : (u : ℍ) * y = y * (v : ℍ) := by
    have h := congrArg Quaternion.linearIsometryEquivTuple.symm hfix
    rw [quaternionTwoSidedAction_apply, LinearIsometryEquiv.symm_apply_apply] at h
    have h' := congrArg (fun a : ℍ => a * (v : ℍ)) h
    simpa only [mul_assoc, Unitary.star_mul_self_of_mem v.property, mul_one] using h'
  have hp (k : ℕ) : (u : ℍ) ^ k * y = y * (v : ℍ) ^ k := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, pow_succ, mul_assoc, hxy, ← mul_assoc, ih, mul_assoc]
  have hvm : (v : ℍ) ^ m = 1 := by
    have hm : (u : ℍ) ^ m = 1 := by
      simpa using congrArg (fun a : unitary ℍ => (a : ℍ)) hu
    have h := hp m
    rw [hm, one_mul] at h
    exact (mul_left_cancel₀ hy) (by simpa using h.symm)
  have hvn : (v : ℍ) ^ n = 1 := by
    simpa using congrArg (fun a : unitary ℍ => (a : ℍ)) hv
  have hv1 : v = 1 := Subtype.ext ((pow_eq_one_iff_of_coprime hcop).mp ⟨hvm, hvn⟩)
  refine ⟨?_, hv1⟩
  apply Subtype.ext
  have h := hxy
  rw [hv1, OneMemClass.coe_one, mul_one] at h
  exact (mul_right_cancel₀ hy) (by simpa using h)

end IndexTheory.SphericalCotangentDefect
