/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.LinearAlgebra.Quaternion.TwoSidedAction

/-! # Fixed points and central stabilizers of two-sided quaternion actions -/

namespace IndexTheory.SphericalCotangentDefect

open scoped Quaternion

local notation "E4" => EuclideanSpace ℝ (Fin 4)

/-- A fixed vector gives the actual quaternion intertwining equation. -/
theorem quaternionTwoSidedAction_fixed_iff (u v : unitary ℍ) (x : E4) :
    quaternionTwoSidedAction (u, v) x = x ↔
      (u : ℍ) * Quaternion.linearIsometryEquivTuple.symm x =
        Quaternion.linearIsometryEquivTuple.symm x * (v : ℍ) := by
  constructor
  · intro h
    have ht := congrArg Quaternion.linearIsometryEquivTuple.symm h
    rw [quaternionTwoSidedAction_apply, LinearIsometryEquiv.symm_apply_apply] at ht
    have hr := congrArg (fun a : ℍ => a * (v : ℍ)) ht
    simpa only [mul_assoc, Unitary.star_mul_self_of_mem v.property, mul_one] using hr
  · intro h
    rw [quaternionTwoSidedAction_apply, h]
    simp only [mul_assoc, Unitary.mul_star_self_of_mem v.property, mul_one,
      LinearIsometryEquiv.apply_symm_apply]

/-- Powers of both factors preserve a common fixed vector. -/
theorem quaternionTwoSidedAction_pow_fixed (u v : unitary ℍ) (x : E4)
    (h : quaternionTwoSidedAction (u, v) x = x) (k : ℕ) :
    quaternionTwoSidedAction (u ^ k, v ^ k) x = x := by
  apply (quaternionTwoSidedAction_fixed_iff _ _ _).mpr
  have hxy := (quaternionTwoSidedAction_fixed_iff u v x).mp h
  change (u : ℍ) ^ k * _ = _ * (v : ℍ) ^ k
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_succ, mul_assoc, hxy, ← mul_assoc, ih, mul_assoc]

/-- An involution in the left factor can fix a nonzero vector only when the
right factor is exactly the same central sign. -/
theorem eq_of_twoSided_fixed_of_sq_eq_one (u v : unitary ℍ)
    {x : E4} (hx : x ≠ 0) (hfix : quaternionTwoSidedAction (u, v) x = x)
    (hu : u ^ 2 = 1) : u = v ∧ ((u : ℍ) = 1 ∨ (u : ℍ) = -1) := by
  let y := Quaternion.linearIsometryEquivTuple.symm x
  have hy : y ≠ 0 := by
    intro h
    apply hx
    apply Quaternion.linearIsometryEquivTuple.symm.injective
    simpa only [map_zero] using h
  have hu' : (u : ℍ) ^ 2 = 1 := by
    simpa using congrArg (fun a : unitary ℍ => (a : ℍ)) hu
  have hs := sq_eq_one_iff.mp hu'
  have hc : Commute (u : ℍ) y := by
    rcases hs with h | h <;> rw [h] <;> simp
  have he := (quaternionTwoSidedAction_fixed_iff u v x).mp hfix
  refine ⟨Subtype.ext ?_, hs⟩
  exact mul_left_cancel₀ hy (hc.eq.symm.trans he)

/-- A scalar negative square is transferred across a nonzero fixed vector. -/
theorem sq_eq_neg_one_of_twoSided_fixed (u v : unitary ℍ)
    {x : E4} (hx : x ≠ 0) (hfix : quaternionTwoSidedAction (u, v) x = x)
    (hv : (v : ℍ) ^ 2 = -1) : (u : ℍ) ^ 2 = -1 := by
  let y := Quaternion.linearIsometryEquivTuple.symm x
  have hy : y ≠ 0 := by
    intro h
    apply hx
    apply Quaternion.linearIsometryEquivTuple.symm.injective
    simpa only [map_zero] using h
  have he := (quaternionTwoSidedAction_fixed_iff _ _ _).mp
    (quaternionTwoSidedAction_pow_fixed u v x hfix 2)
  change (u : ℍ) ^ 2 * y = y * (v : ℍ) ^ 2 at he
  rw [hv] at he
  exact mul_right_cancel₀ hy (by simpa using he)

end IndexTheory.SphericalCotangentDefect
