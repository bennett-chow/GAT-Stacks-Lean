/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.GroupTheory.Quaternion.TetrahedralLinkFamilyCard
import RicciFlow.GroupTheory.Quaternion.BinaryTetrahedralRealization
import RicciFlow.LinearAlgebra.Quaternion.CircleProductAction
import RicciFlow.LinearAlgebra.Quaternion.CyclicRepPowers
import RicciFlow.LinearAlgebra.Quaternion.TwoSidedFixedPoints
import RicciFlow.LinearAlgebra.Orthogonal.QuotientAction

/-! # The actual cubic-linked C(18 * n)–tetrahedral action and its free effective quotient -/

namespace IndexTheory.SphericalCotangentDefect

open BinaryTetrahedral.TetrahedralLinkFamily
open scoped Quaternion

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "S3" => Metric.sphere (0 : E4) 1

variable (n : ℕ) [NeZero n]

/-- Restrict the actual left C(18 * n) and right Hurwitz-unit action to the cubic link. -/
noncomputable def tetrahedralLinkFamilyRawAction : (subgroup n) →* (E4 ≃ₗᵢ[ℝ] E4) :=
  (circleProductAction (18 * n) BinaryTetrahedral.representation).comp (subgroup n).subtype

/-- The link fixes the actual (6n)-th power of the left circle phase. -/
theorem tetrahedralLinkFamily_left_six (g : subgroup n) :
    ZMod.toCircle g.val.1.toAdd ^ (6 * n) =
      ZMod.toCircle (BinaryTetrahedral.cubicCharacter g.val.2).toAdd := by
  have ht := ZMod.toCircle_pow_divisor (show 3 ∣ 18 * n by omega) g.val.1.toAdd
  have hp := congrArg Multiplicative.toAdd g.property
  change ZMod.castHom (by omega : 3 ∣ 18 * n) (ZMod 3) g.val.1.toAdd =
    (BinaryTetrahedral.cubicCharacter g.val.2).toAdd at hp
  simpa only [show (18 * n) / 3 = 6 * n by omega, hp] using ht

private theorem family_left_diagonal :
    (cyclicRep (18 * n) (Multiplicative.ofAdd (9 * n : ZMod (18 * n))) : ℍ) = -1 := by
  have h := ZMod.toCircle_divisor_natCast (show 2 ∣ 18 * n by omega) 1
  simp only [show 18 * n / 2 = 9 * n by omega, Nat.mul_one,
    Nat.cast_mul, Nat.cast_ofNat] at h
  change Quaternion.ofComplex (ZMod.toCircle (9 * n : ZMod (18 * n)) : ℂ) = -1
  rw [h, ZMod.toCircle_half 1]
  change Quaternion.ofComplex (-1) = -1
  rw [map_neg, map_one]

/-- The diagonal pair of negative quaternion units acts trivially. -/
theorem tetrahedralLinkFamilyRawAction_diagonal :
    tetrahedralLinkFamilyRawAction n (diagonal n) = 1 := by
  ext x : 1
  change circleProductAction (18 * n) BinaryTetrahedral.representation (diagonal n).val x = x
  rw [circleProductAction_apply]
  change Quaternion.linearIsometryEquivTuple
    ((cyclicRep (18 * n) (Multiplicative.ofAdd (9 * n : ZMod (18 * n))) : ℍ) *
      Quaternion.linearIsometryEquivTuple.symm x *
        star (BinaryTetrahedral.representation BinaryTetrahedral.centralSign : ℍ)) = x
  rw [family_left_diagonal, BinaryTetrahedral.representation_centralSign]
  simp only [star_neg, star_one, neg_one_mul, mul_neg_one, neg_neg,
    LinearIsometryEquiv.apply_symm_apply]

/-- The explicit diagonal subgroup is contained in the raw representation kernel. -/
theorem centralKernel_le_tetrahedralLinkFamilyRawAction_ker :
    (centralKernel n) ≤ (tetrahedralLinkFamilyRawAction n).ker := by
  rintro g (rfl | rfl)
  · exact map_one _
  · exact tetrahedralLinkFamilyRawAction_diagonal n

/-- The cubic link has no noncentral stabilizers on the nonzero quaternion space. -/
theorem tetrahedralLinkFamilyRawAction_stabilizer (hn : Odd n) (g : subgroup n)
    {x : E4} (hx : x ≠ 0) (hfix : tetrahedralLinkFamilyRawAction n g x = x) :
    g ∈ (centralKernel n) := by
  let u := cyclicRep (18 * n) g.val.1
  let v := BinaryTetrahedral.representation g.val.2
  have hf : quaternionTwoSidedAction (u, v) x = x := hfix
  have hu18 : u ^ (18 * n) = 1 := by
    change cyclicRep (18 * n) g.val.1 ^ (18 * n) = 1
    rw [← map_pow]
    have ht : g.val.1 ^ (18 * n) = 1 := by simpa using pow_card_eq_one (x := g.val.1)
    rw [ht, map_one]
  by_cases hχ : BinaryTetrahedral.cubicCharacter g.val.2 = 1
  · have hv4 : v ^ 4 = 1 := by
      change BinaryTetrahedral.representation g.val.2 ^ 4 = 1
      rw [← map_pow, BinaryTetrahedral.pow_four_of_cubicCharacter_eq_one _ hχ, map_one]
    have hs := eq_one_of_twoSided_fixed_of_coprime (u ^ 2) (v ^ 2)
      (show Nat.Coprime (9 * n) 2 from ((by decide : Odd 9).mul hn).coprime_two_right)
      (by rw [← pow_mul, show 2 * (9 * n) = 18 * n by omega]; exact hu18)
      (by rw [← pow_mul]; exact hv4) hx
      (quaternionTwoSidedAction_pow_fixed u v x hf 2)
    obtain ⟨he, hsign⟩ := eq_of_twoSided_fixed_of_sq_eq_one u v hx hf hs.1
    rcases hsign with hp | hp
    · left
      apply Subtype.ext
      apply Prod.ext
      · apply cyclicRep_injective (18 * n)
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
      · apply cyclicRep_injective (18 * n)
        apply Subtype.ext
        exact hp.trans (family_left_diagonal n).symm
      · apply BinaryTetrahedral.representation_injective
        apply Subtype.ext
        exact ((congrArg (fun a : unitary ℍ => (a : ℍ)) he).symm.trans hp).trans
          BinaryTetrahedral.representation_centralSign.symm
  · have hv6 : v ^ 6 = 1 := by
      change BinaryTetrahedral.representation g.val.2 ^ 6 = 1
      rw [← map_pow, BinaryTetrahedral.pow_six_of_cubicCharacter_ne_one _ hχ, map_one]
    have hs := eq_one_of_twoSided_fixed_of_coprime (u ^ 6) (v ^ 6)
      (Nat.coprime_one_right (3 * n))
      (by rw [← pow_mul, show 6 * (3 * n) = 18 * n by omega]; exact hu18)
      (by rw [pow_one, hv6]) hx (quaternionTwoSidedAction_pow_fixed u v x hf 6)
    have hu6 : (u : ℍ) ^ 6 = 1 := congrArg (fun a : unitary ℍ => (a : ℍ)) hs.1
    have hu6n : (u : ℍ) ^ (6 * n) = 1 := by
      rw [pow_mul, hu6, one_pow]
    change Quaternion.ofComplex (ZMod.toCircle g.val.1.toAdd : ℂ) ^ (6 * n) = 1 at hu6n
    rw [← map_pow, ← Circle.coe_pow, tetrahedralLinkFamily_left_six] at hu6n
    apply False.elim
    apply hχ
    apply Multiplicative.toAdd.injective
    change (BinaryTetrahedral.cubicCharacter g.val.2).toAdd = 0
    apply ZMod.injective_toCircle
    apply Subtype.ext
    apply Quaternion.ofComplex.injective
    simpa using hu6n

/-- The canonical actual action descended through the explicit diagonal subgroup. -/
noncomputable def tetrahedralLinkFamilyAction : (Effective n) →* (E4 ≃ₗᵢ[ℝ] E4) :=
  QuotientGroup.lift (centralKernel n) (tetrahedralLinkFamilyRawAction n)
    (centralKernel_le_tetrahedralLinkFamilyRawAction_ker n)

/-- The descended action keeps the original matrices of each raw representative. -/
@[simp] theorem tetrahedralLinkFamilyAction_mk (g : subgroup n) :
    tetrahedralLinkFamilyAction n (QuotientGroup.mk g) = tetrahedralLinkFamilyRawAction n g := rfl

/-- The specified standard positive orientation is preserved. -/
theorem det_tetrahedralLinkFamilyAction (g : Effective n) :
    LinearMap.det (tetrahedralLinkFamilyAction n g).toLinearEquiv.toLinearMap = 1 :=
  RicciFlow.OrthogonalAction.det_quotient_lift _ _ _
    (fun g => det_circleProductAction (18 * n) BinaryTetrahedral.representation g.val) g

/-- The actual effective cubic-linked action is free on the unit three-sphere. -/
theorem tetrahedralLinkFamilyAction_free (hn : Odd n) (g : Effective n) (x : S3)
    (hfix : tetrahedralLinkFamilyAction n g (x : E4) = x) : g = 1 := by
  apply (RicciFlow.OrthogonalAction.quotient_lift_free_iff _ _ _).mpr _ g x hfix
  intro a y hy
  exact tetrahedralLinkFamilyRawAction_stabilizer n hn a (ne_zero_of_mem_unit_sphere y) hy

/-- The actual raw kernel is exactly the specified two-element diagonal subgroup. -/
theorem tetrahedralLinkFamilyRawAction_kernel (hn : Odd n) :
    (tetrahedralLinkFamilyRawAction n).ker = (centralKernel n) := by
  apply le_antisymm _ (centralKernel_le_tetrahedralLinkFamilyRawAction_ker n)
  intro g hg
  obtain ⟨x, hx⟩ :=
    (NormedSpace.sphere_nonempty (x := (0 : E4)) (r := 1)).mpr (by norm_num)
  apply tetrahedralLinkFamilyRawAction_stabilizer n hn g (ne_zero_of_mem_unit_sphere ⟨x, hx⟩)
  rw [show tetrahedralLinkFamilyRawAction n g = 1 from hg]
  rfl

/-- The actual raw matrices have exactly 72n distinct values. -/
theorem card_range_tetrahedralLinkFamilyRawAction (hn : Odd n) :
    Nat.card (tetrahedralLinkFamilyRawAction n).range = 72 * n := by
  have hr : (tetrahedralLinkFamilyRawAction n).range = (tetrahedralLinkFamilyAction n).range := by
    ext A
    constructor
    · rintro ⟨g, rfl⟩
      exact ⟨QuotientGroup.mk g, rfl⟩
    · rintro ⟨g, rfl⟩
      induction g using QuotientGroup.induction_on with
      | H g => exact ⟨g, rfl⟩
  rw [hr]
  change Nat.card (Set.range (tetrahedralLinkFamilyAction n)) = 72 * n
  rw [Nat.card_range_of_injective
    (RicciFlow.OrthogonalAction.injective_of_free _ (tetrahedralLinkFamilyAction_free n hn))]
  exact effective_card n

end IndexTheory.SphericalCotangentDefect
