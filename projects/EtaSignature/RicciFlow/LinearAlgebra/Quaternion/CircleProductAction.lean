/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.LinearAlgebra.Quaternion.TwoSidedAction

/-! # Coprime products of a left circle action and a faithful right quaternion action -/

namespace IndexTheory.SphericalCotangentDefect

open scoped Quaternion

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "S3" => Metric.sphere (0 : E4) 1

/-- The specified mixed action, using the pinned cyclic and right representations. -/
noncomputable def circleProductAction {G : Type*} [Group G]
    (m : ℕ) [NeZero m] (π : G →* unitary ℍ) :
    Multiplicative (ZMod m) × G →* (E4 ≃ₗᵢ[ℝ] E4) :=
  quaternionTwoSidedAction.comp ((cyclicRep m).prodMap π)

@[simp] theorem circleProductAction_apply {G : Type*} [Group G]
    (m : ℕ) [NeZero m] (π : G →* unitary ℍ)
    (a : Multiplicative (ZMod m)) (g : G) (x : E4) :
    circleProductAction m π (a, g) x = Quaternion.linearIsometryEquivTuple
      ((cyclicRep m a : ℍ) * Quaternion.linearIsometryEquivTuple.symm x * star (π g : ℍ)) :=
  quaternionTwoSidedAction_apply _ _ _

@[simp] theorem circleProductAction_one_right {G : Type*} [Group G]
    (m : ℕ) [NeZero m] (π : G →* unitary ℍ) (a : Multiplicative (ZMod m)) :
    circleProductAction m π (a, 1) = quaternionLeftAction (cyclicRep m a) := by
  change quaternionTwoSidedAction (cyclicRep m a, π 1) = _
  rw [map_one, quaternionTwoSidedAction_one_right]

@[simp] theorem circleProductAction_one_left {G : Type*} [Group G]
    (m : ℕ) [NeZero m] (π : G →* unitary ℍ) (g : G) :
    circleProductAction m π (1, g) = quaternionRightAction (π g) := by
  change quaternionTwoSidedAction (cyclicRep m 1, π g) = _
  rw [map_one, quaternionTwoSidedAction_one_left]

/-- The product representation preserves the standard positive orientation. -/
theorem det_circleProductAction {G : Type*} [Group G]
    (m : ℕ) [NeZero m] (π : G →* unitary ℍ) (g : Multiplicative (ZMod m) × G) :
    LinearMap.det (circleProductAction m π g).toLinearEquiv.toLinearMap = 1 :=
  det_quaternionTwoSidedAction _

/-- Coprime factor orders make the actual action on the unit three-sphere free. -/
theorem circleProductAction_free {G : Type*} [Group G] [Fintype G]
    (m : ℕ) [NeZero m] (π : G →* unitary ℍ) (hπ : Function.Injective π)
    (hcop : m.Coprime (Fintype.card G))
    (g : Multiplicative (ZMod m) × G) (x : S3)
    (hfix : circleProductAction m π g (x : E4) = x) : g = 1 := by
  have hx : (x : E4) ≠ 0 := by
    intro h
    have hxnorm := (mem_sphere_zero_iff_norm.mp x.property)
    rw [h, norm_zero] at hxnorm
    exact zero_ne_one hxnorm
  have hleft : cyclicRep m g.1 ^ m = 1 := by
    rw [← map_pow]
    have hg : g.1 ^ m = 1 := by simpa using (pow_card_eq_one (x := g.1))
    rw [hg, map_one]
  have hright : π g.2 ^ Fintype.card G = 1 := by rw [← map_pow, pow_card_eq_one, map_one]
  obtain ⟨hl, hr⟩ := eq_one_of_twoSided_fixed_of_coprime _ _ hcop hleft hright hx hfix
  apply Prod.ext
  · exact (cyclicRep_injective m) (by simpa using hl)
  · exact hπ (by simpa using hr)

end IndexTheory.SphericalCotangentDefect
