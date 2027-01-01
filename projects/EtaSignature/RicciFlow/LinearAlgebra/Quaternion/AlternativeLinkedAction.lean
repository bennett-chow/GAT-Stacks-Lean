/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.GroupTheory.Quaternion.AlternativeLinkEquiv
import RicciFlow.LinearAlgebra.Quaternion.CentralCircleProduct
import RicciFlow.LinearAlgebra.Quaternion.TwoSidedStabilizers

/-! # The actual alternative binary-linked quaternion actions -/

namespace IndexTheory.SphericalCotangentDefect

open QuaternionGroup QuaternionGroup.AlternativeLink
open scoped Quaternion

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "S3" => Metric.sphere (0 : E4) 1

variable (m n : ℕ) [NeZero m] [NeZero n] (hn : Even n) (ε : ZMod 2)

local notation "K" => centralKernel m n hn ε

/-- Restrict the specified circle/right-quaternion action to the actual parity fiber. -/
noncomputable def alternativeLinkedRawAction : Raw m n hn ε →* (E4 ≃ₗᵢ[ℝ] E4) :=
  (circleProductAction (2 * m) (binaryDihedralRep n)).comp
    (Raw m n hn ε).subtype

/-- Every element of the explicitly tested diagonal intersection acts trivially. -/
private theorem centralKernel_le_alternativeLinkedRawAction_ker :
    K ≤ (alternativeLinkedRawAction m n hn ε).ker := by
  intro g hg
  rcases (CyclicCharacterLink.mem_centralKernel_iff m _ _ _ g).mp hg with hg | hg
  · change circleProductAction (2 * m) (binaryDihedralRep n) g.val = 1
    rw [hg, map_one]
  · change quaternionTwoSidedAction (cyclicRep (2 * m) g.val.1, (binaryDihedralRep n) g.val.2) = 1
    rw [hg]
    apply (quaternionTwoSidedAction_eq_one_iff _ _).mpr
    constructor
    · apply Subtype.ext
      exact (cyclicRep_half m).trans (binaryDihedralRep_half n).symm
    · exact Or.inr (cyclicRep_half m)

/-- The algebraic diagonal intersection is the full real representation kernel,
for every positive parameter, without a freeness assumption. -/
theorem alternativeLinkedRawAction_kernel : (alternativeLinkedRawAction m n hn ε).ker = K := by
  apply le_antisymm _ (centralKernel_le_alternativeLinkedRawAction_ker m n hn ε)
  intro g hg
  have ha : quaternionTwoSidedAction
      (cyclicRep (2 * m) g.val.1, binaryDihedralRep n g.val.2) = 1 := hg
  obtain ⟨he, hs⟩ := (quaternionTwoSidedAction_eq_one_iff _ _).mp ha
  apply (CyclicCharacterLink.mem_centralKernel_iff m _ _ _ g).mpr
  rcases hs with hp | hp
  · left
    apply Prod.ext
    · apply cyclicRep_injective (2 * m)
      apply Subtype.ext
      simpa using hp
    · apply (binaryDihedralRep_injective n)
      apply Subtype.ext
      change ((binaryDihedralRep n) g.val.2 : ℍ) = ((binaryDihedralRep n) 1 : ℍ)
      simpa only [map_one, OneMemClass.coe_one] using
        (congrArg (fun a : unitary ℍ => (a : ℍ)) he).symm.trans hp
  · right
    apply Prod.ext
    · apply cyclicRep_injective (2 * m)
      apply Subtype.ext
      exact hp.trans (cyclicRep_half m).symm
    · apply (binaryDihedralRep_injective n)
      apply Subtype.ext
      exact ((congrArg (fun a : unitary ℍ => (a : ℍ)) he).symm.trans hp).trans
        (binaryDihedralRep_half n).symm

/-- The actual action descended to its explicit finite effective quotient. -/
noncomputable def alternativeLinkedAction : Effective m n hn ε →* (E4 ≃ₗᵢ[ℝ] E4) :=
  QuotientGroup.lift K (alternativeLinkedRawAction m n hn ε)
    (centralKernel_le_alternativeLinkedRawAction_ker m n hn ε)

/-- Quotient representatives retain exactly their original real matrices. -/
@[simp] theorem alternativeLinkedAction_mk (g : Raw m n hn ε) :
    alternativeLinkedAction m n hn ε (QuotientGroup.mk g) =
      alternativeLinkedRawAction m n hn ε g := rfl

/-- The effective action is faithful at all positive parameters, including nonfree ones. -/
theorem alternativeLinkedAction_injective :
    Function.Injective (alternativeLinkedAction m n hn ε) := by
  apply (QuotientGroup.injective_lift_iff _ _ _).mpr
  exact (alternativeLinkedRawAction_kernel m n hn ε).symm

/-- Every actual quotient matrix preserves the fixed positive orientation. -/
theorem det_alternativeLinkedAction (g : Effective m n hn ε) :
    LinearMap.det (alternativeLinkedAction m n hn ε g).toLinearEquiv.toLinearMap = 1 :=
  RicciFlow.OrthogonalAction.det_quotient_lift _ _ _
    (fun g => det_circleProductAction (2 * m) (binaryDihedralRep n) g.val) g

/-- At odd parameters, the computable splitting preserves the actual matrices. -/
theorem alternativeLinkedAction_eq_comp (hm : Odd m) :
    alternativeLinkedAction m n hn ε =
      (circleProductAction m (binaryDihedralRep n)).comp (oddEquiv m n hm hn ε).toMonoidHom := by
  apply MonoidHom.ext
  intro g
  induction g using QuotientGroup.induction_on with
  | H g =>
    change circleProductAction (2 * m) (binaryDihedralRep n) g.val =
      circleProductAction m (binaryDihedralRep n) (oddEquiv m n hm hn ε (QuotientGroup.mk' K g))
    rw [oddEquiv_apply_mk]
    exact congrArg (fun f => f g.val)
      (circleProductAction_centralMap m hm (a n) (a_half_sq n) (a_half_commute n)
        (binaryDihedralRep n) (binaryDihedralRep_half n))

/-- The inverse splitting preserves every actual matrix, also on nonfree odd parameters. -/
theorem alternativeLinkedAction_oddEquiv_symm (hm : Odd m)
    (g : Multiplicative (ZMod m) × QuaternionGroup n) :
    alternativeLinkedAction m n hn ε ((oddEquiv m n hm hn ε).symm g) =
      circleProductAction m (binaryDihedralRep n) g := by
  rw [alternativeLinkedAction_eq_comp m n hn ε hm]
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply]

/-- Coprime factor orders supply actual sphere freeness internally. -/
theorem alternativeLinkedAction_free (hcop : m.Coprime (Fintype.card (QuaternionGroup n)))
    (g : Effective m n hn ε) (x : S3)
    (hfix : alternativeLinkedAction m n hn ε g (x : E4) = x) : g = 1 := by
  have hm : Odd m := (hcop.of_dvd_right (by rw [QuaternionGroup.card]; omega)).odd_of_right
  rw [alternativeLinkedAction_eq_comp m n hn ε hm] at hfix
  have he := circleProductAction_free m (binaryDihedralRep n) (binaryDihedralRep_injective n)
    hcop (oddEquiv m n hm hn ε g) x hfix
  apply (oddEquiv m n hm hn ε).injective
  simpa only [map_one] using he

end IndexTheory.SphericalCotangentDefect
