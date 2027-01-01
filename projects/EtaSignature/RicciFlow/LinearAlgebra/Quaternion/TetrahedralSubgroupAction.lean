/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.LinearAlgebra.Quaternion.TetrahedralInverseLinkAction

/-! # Effective actions of arbitrary subgroups of the cyclic tetrahedral product

The quotient is by the actual representation kernel. Arbitrary subgroups do not
supply an executable membership test; the finite instances here are deliberately
noncomputable and are never used as an arithmetic input converter.
-/

namespace IndexTheory.SphericalCotangentDefect

open scoped Quaternion

local notation "E4" => EuclideanSpace ℝ (Fin 4)

variable (m : ℕ) [NeZero m]
  (H : Subgroup (Multiplicative (ZMod (6 * m)) × BinaryTetrahedral.Group))

/-- Restrict the specified left circle and right Hurwitz-unit representation. -/
noncomputable def tetrahedralSubgroupRawAction : H →* (E4 ≃ₗᵢ[ℝ] E4) :=
  (circleProductAction (6 * m) BinaryTetrahedral.representation).comp H.subtype

/-- The effective group of the specified actual subgroup representation. -/
abbrev TetrahedralEffective := H ⧸ (tetrahedralSubgroupRawAction m H).ker

/-- Descend the actual matrices through their full kernel. -/
noncomputable def tetrahedralSubgroupAction : TetrahedralEffective m H →* (E4 ≃ₗᵢ[ℝ] E4) :=
  QuotientGroup.lift _ (tetrahedralSubgroupRawAction m H) le_rfl

/-- Each effective element acts by its raw representative's actual matrix. -/
@[simp] theorem tetrahedralSubgroupAction_mk (g : H) :
    tetrahedralSubgroupAction m H (QuotientGroup.mk g) =
      tetrahedralSubgroupRawAction m H g := rfl

/-- The quotient action is faithful, including at parameters where it is not free. -/
theorem tetrahedralSubgroupAction_injective :
    Function.Injective (tetrahedralSubgroupAction m H) :=
  (QuotientGroup.injective_lift_iff _ _ _).mpr rfl

/-- Every effective matrix preserves the specified standard orientation. -/
theorem det_tetrahedralSubgroupAction (g : TetrahedralEffective m H) :
    LinearMap.det (tetrahedralSubgroupAction m H g).toLinearEquiv.toLinearMap = 1 :=
  RicciFlow.OrthogonalAction.det_quotient_lift _ _ _
    (fun g => det_circleProductAction (6 * m) BinaryTetrahedral.representation g.val) g

/-- The full raw kernel is precisely the intersection with the two diagonal signs. -/
theorem mem_tetrahedralSubgroupRawAction_ker_iff (g : H) :
    g ∈ (tetrahedralSubgroupRawAction m H).ker ↔ g.val = 1 ∨
      g.val = (Multiplicative.ofAdd (3 * m : ZMod (6 * m)), BinaryTetrahedral.centralSign) := by
  let u := cyclicRep (6 * m) g.val.1
  let v := BinaryTetrahedral.representation g.val.2
  have hd : (cyclicRep (6 * m) (Multiplicative.ofAdd (3 * m : ZMod (6 * m))) : ℍ) = -1 := by
    have h := (quaternionTwoSidedAction_eq_one_iff _ _).mp
      (tetrahedralCubicLinkRawAction_diagonal m)
    exact (congrArg (fun a : unitary ℍ => (a : ℍ)) h.1).trans
      BinaryTetrahedral.representation_centralSign
  constructor
  · intro hg
    obtain ⟨he, hp | hp⟩ := (quaternionTwoSidedAction_eq_one_iff u v).mp hg
    · left
      apply Prod.ext
      · apply cyclicRep_injective (6 * m)
        apply Subtype.ext
        simpa using hp
      · apply BinaryTetrahedral.representation_injective
        apply Subtype.ext
        change (v : ℍ) = (BinaryTetrahedral.representation 1 : ℍ)
        simpa only [map_one, OneMemClass.coe_one] using
          (congrArg (fun a : unitary ℍ => (a : ℍ)) he).symm.trans hp
    · right
      apply Prod.ext
      · apply cyclicRep_injective (6 * m)
        apply Subtype.ext
        exact hp.trans hd.symm
      · apply BinaryTetrahedral.representation_injective
        apply Subtype.ext
        exact ((congrArg (fun a : unitary ℍ => (a : ℍ)) he).symm.trans hp).trans
          BinaryTetrahedral.representation_centralSign.symm
  · rintro (hg | hg)
    · change circleProductAction (6 * m) BinaryTetrahedral.representation g.val = 1
      rw [hg, map_one]
    · change circleProductAction (6 * m) BinaryTetrahedral.representation g.val = 1
      rw [hg]
      exact tetrahedralCubicLinkRawAction_diagonal m

/-- A mathematical finite enumeration, not an executable arbitrary-subgroup classifier. -/
noncomputable instance tetrahedralEffectiveFintype : Fintype (TetrahedralEffective m H) :=
  Fintype.ofFinite _

/-- Equality on arbitrary real-action quotients is classical. -/
noncomputable instance tetrahedralEffectiveDecidableEq : DecidableEq (TetrahedralEffective m H) :=
  Classical.decEq _

end IndexTheory.SphericalCotangentDefect
