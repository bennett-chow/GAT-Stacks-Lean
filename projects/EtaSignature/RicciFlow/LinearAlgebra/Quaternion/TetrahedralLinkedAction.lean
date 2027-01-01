/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.GroupTheory.Quaternion.TetrahedralLinkCard
import RicciFlow.GroupTheory.Quaternion.BinaryTetrahedralRealization
import RicciFlow.LinearAlgebra.Quaternion.CircleProductAction
import RicciFlow.LinearAlgebra.Quaternion.CyclicRepPowers
import RicciFlow.LinearAlgebra.Quaternion.TwoSidedFixedPoints
import RicciFlow.LinearAlgebra.Orthogonal.QuotientAction

/-! # The actual cubic-linked C18–tetrahedral action and its free effective quotient -/

namespace IndexTheory.SphericalCotangentDefect

open BinaryTetrahedral.TetrahedralLink
open scoped Quaternion

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "S3" => Metric.sphere (0 : E4) 1

/-- Restrict the actual left C18 and right Hurwitz-unit action to the cubic link. -/
noncomputable def tetrahedralLinkedRawAction : subgroup →* (E4 ≃ₗᵢ[ℝ] E4) :=
  (circleProductAction 18 BinaryTetrahedral.representation).comp subgroup.subtype

/-- The link fixes the actual sixth power of the left circle phase. -/
theorem tetrahedralLinked_left_six (g : subgroup) :
    ZMod.toCircle g.val.1.toAdd ^ 6 =
      ZMod.toCircle (BinaryTetrahedral.cubicCharacter g.val.2).toAdd := by
  have ht := ZMod.toCircle_pow_divisor (show 3 ∣ 18 by decide) g.val.1.toAdd
  have hp := congrArg Multiplicative.toAdd g.property
  change ZMod.castHom (by decide : 3 ∣ 18) (ZMod 3) g.val.1.toAdd =
    (BinaryTetrahedral.cubicCharacter g.val.2).toAdd at hp
  simpa only [show 18 / 3 = 6 from rfl, hp] using ht

/-- The diagonal pair of negative quaternion units acts trivially. -/
theorem tetrahedralLinkedRawAction_diagonal : tetrahedralLinkedRawAction diagonal = 1 := by
  ext x : 1
  change circleProductAction 18 BinaryTetrahedral.representation diagonal.val x = x
  rw [circleProductAction_apply]
  change Quaternion.linearIsometryEquivTuple
    ((cyclicRep 18 (Multiplicative.ofAdd (9 : ZMod 18)) : ℍ) *
      Quaternion.linearIsometryEquivTuple.symm x *
        star (BinaryTetrahedral.representation BinaryTetrahedral.centralSign : ℍ)) = x
  have hhalf : (cyclicRep 18 (Multiplicative.ofAdd (9 : ZMod 18)) : ℍ) = -1 := by
    simpa using cyclicRep_half 9
  rw [hhalf, BinaryTetrahedral.representation_centralSign]
  simp only [star_neg, star_one, neg_one_mul, mul_neg_one, neg_neg,
    LinearIsometryEquiv.apply_symm_apply]

/-- The explicit diagonal subgroup is contained in the raw representation kernel. -/
theorem centralKernel_le_tetrahedralLinkedRawAction_ker :
    centralKernel ≤ tetrahedralLinkedRawAction.ker := by
  rintro g (rfl | rfl)
  · exact map_one _
  · exact tetrahedralLinkedRawAction_diagonal

/-- The cubic link has no noncentral stabilizers on the nonzero quaternion space. -/
theorem tetrahedralLinkedRawAction_stabilizer (g : subgroup)
    {x : E4} (hx : x ≠ 0) (hfix : tetrahedralLinkedRawAction g x = x) :
    g ∈ centralKernel := by
  let u := cyclicRep 18 g.val.1
  let v := BinaryTetrahedral.representation g.val.2
  have hf : quaternionTwoSidedAction (u, v) x = x := hfix
  have hu18 : u ^ 18 = 1 := by
    change cyclicRep 18 g.val.1 ^ 18 = 1
    rw [← map_pow]
    have ht : g.val.1 ^ 18 = 1 := by simpa using pow_card_eq_one (x := g.val.1)
    rw [ht, map_one]
  by_cases hχ : BinaryTetrahedral.cubicCharacter g.val.2 = 1
  · have hv4 : v ^ 4 = 1 := by
      change BinaryTetrahedral.representation g.val.2 ^ 4 = 1
      rw [← map_pow, BinaryTetrahedral.pow_four_of_cubicCharacter_eq_one _ hχ, map_one]
    have hs := eq_one_of_twoSided_fixed_of_coprime (u ^ 2) (v ^ 2)
      (show Nat.Coprime 9 2 by decide) (by rw [← pow_mul]; exact hu18)
      (by rw [← pow_mul]; exact hv4) hx
      (quaternionTwoSidedAction_pow_fixed u v x hf 2)
    obtain ⟨he, hsign⟩ := eq_of_twoSided_fixed_of_sq_eq_one u v hx hf hs.1
    rcases hsign with hp | hp
    · left
      apply Subtype.ext
      apply Prod.ext
      · apply cyclicRep_injective 18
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
      · apply cyclicRep_injective 18
        apply Subtype.ext
        exact hp.trans (cyclicRep_half 9).symm
      · apply BinaryTetrahedral.representation_injective
        apply Subtype.ext
        exact ((congrArg (fun a : unitary ℍ => (a : ℍ)) he).symm.trans hp).trans
          BinaryTetrahedral.representation_centralSign.symm
  · have hv6 : v ^ 6 = 1 := by
      change BinaryTetrahedral.representation g.val.2 ^ 6 = 1
      rw [← map_pow, BinaryTetrahedral.pow_six_of_cubicCharacter_ne_one _ hχ, map_one]
    have hs := eq_one_of_twoSided_fixed_of_coprime (u ^ 6) (v ^ 6)
      (show Nat.Coprime 3 1 by decide) (by rw [← pow_mul]; exact hu18)
      (by rw [pow_one, hv6]) hx (quaternionTwoSidedAction_pow_fixed u v x hf 6)
    have hu6 : (u : ℍ) ^ 6 = 1 := congrArg (fun a : unitary ℍ => (a : ℍ)) hs.1
    change Quaternion.ofComplex (ZMod.toCircle g.val.1.toAdd : ℂ) ^ 6 = 1 at hu6
    rw [← map_pow, ← Circle.coe_pow, tetrahedralLinked_left_six] at hu6
    apply False.elim
    apply hχ
    apply Multiplicative.toAdd.injective
    change (BinaryTetrahedral.cubicCharacter g.val.2).toAdd = 0
    apply ZMod.injective_toCircle
    apply Subtype.ext
    apply Quaternion.ofComplex.injective
    simpa using hu6

/-- The canonical actual action descended through the explicit diagonal subgroup. -/
noncomputable def tetrahedralLinkedAction : Effective →* (E4 ≃ₗᵢ[ℝ] E4) :=
  QuotientGroup.lift centralKernel tetrahedralLinkedRawAction
    centralKernel_le_tetrahedralLinkedRawAction_ker

/-- The descended action keeps the original matrices of each raw representative. -/
@[simp] theorem tetrahedralLinkedAction_mk (g : subgroup) :
    tetrahedralLinkedAction (QuotientGroup.mk g) = tetrahedralLinkedRawAction g := rfl

/-- The specified standard positive orientation is preserved. -/
theorem det_tetrahedralLinkedAction (g : Effective) :
    LinearMap.det (tetrahedralLinkedAction g).toLinearEquiv.toLinearMap = 1 :=
  RicciFlow.OrthogonalAction.det_quotient_lift _ _ _
    (fun g => det_circleProductAction 18 BinaryTetrahedral.representation g.val) g

/-- The actual effective cubic-linked action is free on the unit three-sphere. -/
theorem tetrahedralLinkedAction_free (g : Effective) (x : S3)
    (hfix : tetrahedralLinkedAction g (x : E4) = x) : g = 1 := by
  apply (RicciFlow.OrthogonalAction.quotient_lift_free_iff _ _ _).mpr _ g x hfix
  intro a y hy
  exact tetrahedralLinkedRawAction_stabilizer a (ne_zero_of_mem_unit_sphere y) hy

/-- The actual raw kernel is exactly the specified two-element diagonal subgroup. -/
theorem tetrahedralLinkedRawAction_kernel :
    tetrahedralLinkedRawAction.ker = centralKernel := by
  apply le_antisymm _ centralKernel_le_tetrahedralLinkedRawAction_ker
  intro g hg
  obtain ⟨x, hx⟩ :=
    (NormedSpace.sphere_nonempty (x := (0 : E4)) (r := 1)).mpr (by norm_num)
  apply tetrahedralLinkedRawAction_stabilizer g (ne_zero_of_mem_unit_sphere ⟨x, hx⟩)
  rw [show tetrahedralLinkedRawAction g = 1 from hg]
  rfl

/-- The actual raw matrices have exactly 72 distinct values. -/
theorem card_range_tetrahedralLinkedRawAction :
    Nat.card tetrahedralLinkedRawAction.range = 72 := by
  have hr : tetrahedralLinkedRawAction.range = tetrahedralLinkedAction.range := by
    ext A
    constructor
    · rintro ⟨g, rfl⟩
      exact ⟨QuotientGroup.mk g, rfl⟩
    · rintro ⟨g, rfl⟩
      induction g using QuotientGroup.induction_on with
      | H g => exact ⟨g, rfl⟩
  rw [hr]
  change Nat.card (Set.range tetrahedralLinkedAction) = 72
  rw [Nat.card_range_of_injective
    (RicciFlow.OrthogonalAction.injective_of_free _ tetrahedralLinkedAction_free)]
  exact effective_card

end IndexTheory.SphericalCotangentDefect
