/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.GroupTheory.Quaternion.BinaryOctahedralLink
import RicciFlow.GroupTheory.Quaternion.BinaryOctahedralWitnesses
import RicciFlow.LinearAlgebra.Quaternion.CentralCircleProduct
import RicciFlow.LinearAlgebra.Quaternion.TwoSidedStabilizers

/-! # The actual cyclic–octahedral linked action and its unconditional kernel -/

namespace IndexTheory.SphericalCotangentDefect

open BinaryOctahedral BinaryOctahedral.ParityLink
open scoped Quaternion

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "S3" => Metric.sphere (0 : E4) 1

variable (m : ℕ) [NeZero m]

local notation "K" => CyclicCharacterLink.centralKernel m BinaryOctahedral.parity
  (Subtype.mk centralSign centralSign_mem_center) centralSign_sq

/-- Restrict the specified circle/right-quaternion action to the actual parity fiber. -/
noncomputable def octahedralLinkedRawAction : Raw m →* (E4 ≃ₗᵢ[ℝ] E4) :=
  (circleProductAction (2 * m) representation).comp
    (CyclicCharacterLink.subgroup m BinaryOctahedral.parity).subtype

/-- Every element of the explicitly tested diagonal intersection acts trivially. -/
theorem centralKernel_le_octahedralLinkedRawAction_ker :
    K ≤ (octahedralLinkedRawAction m).ker := by
  intro g hg
  rcases (CyclicCharacterLink.mem_centralKernel_iff m _ _ _ g).mp hg with hg | hg
  · change circleProductAction (2 * m) representation g.val = 1
    rw [hg, map_one]
  · change quaternionTwoSidedAction (cyclicRep (2 * m) g.val.1, representation g.val.2) = 1
    rw [hg]
    apply (quaternionTwoSidedAction_eq_one_iff _ _).mpr
    constructor
    · apply Subtype.ext
      exact (cyclicRep_half m).trans representation_centralSign.symm
    · exact Or.inr (cyclicRep_half m)

/-- The algebraic diagonal intersection is the full real representation kernel,
for every positive parameter, without a freeness assumption. -/
theorem octahedralLinkedRawAction_kernel : (octahedralLinkedRawAction m).ker = K := by
  apply le_antisymm _ (centralKernel_le_octahedralLinkedRawAction_ker m)
  intro g hg
  have ha : quaternionTwoSidedAction (cyclicRep (2 * m) g.val.1, representation g.val.2) = 1 := hg
  obtain ⟨he, hs⟩ := (quaternionTwoSidedAction_eq_one_iff _ _).mp ha
  apply (CyclicCharacterLink.mem_centralKernel_iff m _ _ _ g).mpr
  rcases hs with hp | hp
  · left
    apply Prod.ext
    · apply cyclicRep_injective (2 * m)
      apply Subtype.ext
      simpa using hp
    · apply representation_injective
      apply Subtype.ext
      change (representation g.val.2 : ℍ) = (representation 1 : ℍ)
      simpa only [map_one, OneMemClass.coe_one] using
        (congrArg (fun a : unitary ℍ => (a : ℍ)) he).symm.trans hp
  · right
    apply Prod.ext
    · apply cyclicRep_injective (2 * m)
      apply Subtype.ext
      exact hp.trans (cyclicRep_half m).symm
    · apply representation_injective
      apply Subtype.ext
      exact ((congrArg (fun a : unitary ℍ => (a : ℍ)) he).symm.trans hp).trans
        representation_centralSign.symm

/-- The actual action descended to its explicit finite effective quotient. -/
noncomputable def octahedralLinkedAction : Effective m →* (E4 ≃ₗᵢ[ℝ] E4) :=
  QuotientGroup.lift K (octahedralLinkedRawAction m)
    (centralKernel_le_octahedralLinkedRawAction_ker m)

/-- Quotient representatives retain exactly their original real matrices. -/
@[simp] theorem octahedralLinkedAction_mk (g : Raw m) :
    octahedralLinkedAction m (QuotientGroup.mk g) = octahedralLinkedRawAction m g := rfl

/-- The effective action is faithful at all positive parameters, including nonfree ones. -/
theorem octahedralLinkedAction_injective : Function.Injective (octahedralLinkedAction m) := by
  apply (QuotientGroup.injective_lift_iff _ _ _).mpr
  exact (octahedralLinkedRawAction_kernel m).symm

/-- Every actual quotient matrix preserves the fixed positive orientation. -/
theorem det_octahedralLinkedAction (g : Effective m) :
    LinearMap.det (octahedralLinkedAction m g).toLinearEquiv.toLinearMap = 1 :=
  RicciFlow.OrthogonalAction.det_quotient_lift _ _ _
    (fun g => det_circleProductAction (2 * m) representation g.val) g

/-- At odd parameters, the computable splitting preserves the actual matrices. -/
theorem octahedralLinkedAction_eq_comp (hm : Odd m) :
    octahedralLinkedAction m =
      (circleProductAction m representation).comp (oddEquiv m hm).toMonoidHom := by
  apply MonoidHom.ext
  intro g
  induction g using QuotientGroup.induction_on with
  | H g =>
    change circleProductAction (2 * m) representation g.val =
      circleProductAction m representation (oddEquiv m hm (QuotientGroup.mk' K g))
    rw [oddEquiv_apply_mk]
    exact congrArg (fun f => f g.val)
      (circleProductAction_centralMap m hm centralSign centralSign_sq centralSign_commute
        representation representation_centralSign)

/-- Coprimality with the actual octahedral order gives sphere freeness internally. -/
theorem octahedralLinkedAction_free (hcop : m.Coprime 48) (g : Effective m) (x : S3)
    (hfix : octahedralLinkedAction m g (x : E4) = x) : g = 1 := by
  have hm : Odd m := (hcop.of_dvd_right (by decide : 2 ∣ 48)).odd_of_right
  rw [octahedralLinkedAction_eq_comp m hm] at hfix
  have he := circleProductAction_free m representation representation_injective
    (by simpa only [card] using hcop) (oddEquiv m hm g) x hfix
  apply (oddEquiv m hm).injective
  simpa only [map_one] using he

end IndexTheory.SphericalCotangentDefect
