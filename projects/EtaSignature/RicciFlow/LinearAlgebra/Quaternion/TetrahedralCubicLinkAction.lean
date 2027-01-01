/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.GroupTheory.Quaternion.CubicLink
import RicciFlow.GroupTheory.Quaternion.BinaryTetrahedralRealization
import RicciFlow.LinearAlgebra.Quaternion.CircleProductAction
import RicciFlow.LinearAlgebra.Quaternion.CyclicRepPowers
import RicciFlow.LinearAlgebra.Quaternion.TwoSidedStabilizers
import RicciFlow.LinearAlgebra.Orthogonal.QuotientAction

/-! # The actual cubic-linked C(6m)–tetrahedral action and its diagonal quotient -/

namespace IndexTheory.SphericalCotangentDefect

open BinaryTetrahedral.CubicLink
open scoped Quaternion

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "S3" => Metric.sphere (0 : E4) 1

variable (m : ℕ) [NeZero m]

/-- Restrict the actual left C(6 * m) and right Hurwitz-unit action to the cubic link. -/
noncomputable def tetrahedralCubicLinkRawAction : (subgroup m) →* (E4 ≃ₗᵢ[ℝ] E4) :=
  (circleProductAction (6 * m) BinaryTetrahedral.representation).comp (subgroup m).subtype

/-- The link fixes the actual (2m)-th power of the left circle phase. -/
theorem tetrahedralCubicLink_left_two (g : subgroup m) :
    ZMod.toCircle g.val.1.toAdd ^ (2 * m) =
      ZMod.toCircle (BinaryTetrahedral.cubicCharacter g.val.2).toAdd := by
  have ht := ZMod.toCircle_pow_divisor (show 3 ∣ 6 * m by omega) g.val.1.toAdd
  have hp := congrArg Multiplicative.toAdd g.property
  change ZMod.castHom (by omega : 3 ∣ 6 * m) (ZMod 3) g.val.1.toAdd =
    (BinaryTetrahedral.cubicCharacter g.val.2).toAdd at hp
  simpa only [show (6 * m) / 3 = 2 * m by omega, hp] using ht

private theorem cubicLink_left_diagonal :
    (cyclicRep (6 * m) (Multiplicative.ofAdd (3 * m : ZMod (6 * m))) : ℍ) = -1 := by
  have h := ZMod.toCircle_divisor_natCast (show 2 ∣ 6 * m by omega) 1
  simp only [show 6 * m / 2 = 3 * m by omega, Nat.mul_one,
    Nat.cast_mul, Nat.cast_ofNat] at h
  change Quaternion.ofComplex (ZMod.toCircle (3 * m : ZMod (6 * m)) : ℂ) = -1
  rw [h, ZMod.toCircle_half 1]
  change Quaternion.ofComplex (-1) = -1
  rw [map_neg, map_one]

/-- The diagonal pair of negative quaternion units acts trivially. -/
theorem tetrahedralCubicLinkRawAction_diagonal :
    tetrahedralCubicLinkRawAction m (diagonal m) = 1 := by
  ext x : 1
  change circleProductAction (6 * m) BinaryTetrahedral.representation (diagonal m).val x = x
  rw [circleProductAction_apply]
  change Quaternion.linearIsometryEquivTuple
    ((cyclicRep (6 * m) (Multiplicative.ofAdd (3 * m : ZMod (6 * m))) : ℍ) *
      Quaternion.linearIsometryEquivTuple.symm x *
        star (BinaryTetrahedral.representation BinaryTetrahedral.centralSign : ℍ)) = x
  rw [cubicLink_left_diagonal, BinaryTetrahedral.representation_centralSign]
  simp only [star_neg, star_one, neg_one_mul, mul_neg_one, neg_neg,
    LinearIsometryEquiv.apply_symm_apply]

/-- The explicit diagonal subgroup is contained in the raw representation kernel. -/
theorem centralKernel_le_tetrahedralCubicLinkRawAction_ker :
    (centralKernel m) ≤ (tetrahedralCubicLinkRawAction m).ker := by
  rintro g (rfl | rfl)
  · exact map_one _
  · exact tetrahedralCubicLinkRawAction_diagonal m

/-- The canonical actual action descended through the explicit diagonal subgroup. -/
noncomputable def tetrahedralCubicLinkAction : (Effective m) →* (E4 ≃ₗᵢ[ℝ] E4) :=
  QuotientGroup.lift (centralKernel m) (tetrahedralCubicLinkRawAction m)
    (centralKernel_le_tetrahedralCubicLinkRawAction_ker m)

/-- The descended action keeps the original matrices of each raw representative. -/
@[simp] theorem tetrahedralCubicLinkAction_mk (g : subgroup m) :
    tetrahedralCubicLinkAction m (QuotientGroup.mk g) = tetrahedralCubicLinkRawAction m g := rfl

/-- The specified standard positive orientation is preserved. -/
theorem det_tetrahedralCubicLinkAction (g : Effective m) :
    LinearMap.det (tetrahedralCubicLinkAction m g).toLinearEquiv.toLinearMap = 1 :=
  RicciFlow.OrthogonalAction.det_quotient_lift _ _ _
    (fun g => det_circleProductAction (6 * m) BinaryTetrahedral.representation g.val) g

/-- The full raw kernel is exactly the diagonal for every positive parameter. -/
theorem tetrahedralCubicLinkRawAction_kernel :
    (tetrahedralCubicLinkRawAction m).ker = centralKernel m := by
  apply le_antisymm _ (centralKernel_le_tetrahedralCubicLinkRawAction_ker m)
  intro g hg
  let u := cyclicRep (6 * m) g.val.1
  let v := BinaryTetrahedral.representation g.val.2
  have ha : quaternionTwoSidedAction (u, v) = 1 := hg
  obtain ⟨he, hsign⟩ := (quaternionTwoSidedAction_eq_one_iff u v).mp ha
  rcases hsign with hp | hp
  · left
    apply Subtype.ext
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
    apply Subtype.ext
    apply Prod.ext
    · apply cyclicRep_injective (6 * m)
      apply Subtype.ext
      exact hp.trans (cubicLink_left_diagonal m).symm
    · apply BinaryTetrahedral.representation_injective
      apply Subtype.ext
      exact ((congrArg (fun a : unitary ℍ => (a : ℍ)) he).symm.trans hp).trans
        BinaryTetrahedral.representation_centralSign.symm

/-- The diagonal quotient acts faithfully even at the nonfree parameters. -/
theorem tetrahedralCubicLinkAction_injective :
    Function.Injective (tetrahedralCubicLinkAction m) := by
  apply (QuotientGroup.injective_lift_iff _ _ _).mpr
  exact (tetrahedralCubicLinkRawAction_kernel m).symm

/-- There are exactly `24m` distinct actual raw matrices. -/
theorem card_range_tetrahedralCubicLinkRawAction :
    Nat.card (tetrahedralCubicLinkRawAction m).range = 24 * m := by
  have hr : (tetrahedralCubicLinkRawAction m).range = (tetrahedralCubicLinkAction m).range := by
    ext A
    constructor
    · rintro ⟨g, rfl⟩
      exact ⟨QuotientGroup.mk g, rfl⟩
    · rintro ⟨g, rfl⟩
      induction g using QuotientGroup.induction_on with
      | H g => exact ⟨g, rfl⟩
  rw [hr]
  change Nat.card (Set.range (tetrahedralCubicLinkAction m)) = 24 * m
  rw [Nat.card_range_of_injective (tetrahedralCubicLinkAction_injective m)]
  exact effective_card m

end IndexTheory.SphericalCotangentDefect
