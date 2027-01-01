/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.EtaSignature.TetrahedralLinkFamilyEta
import RicciFlow.EtaSignature.TetrahedralLinkedEta
import RicciFlow.EtaSignature.ActionEquivalence

/-! # Exact compatibility with the accepted C18–T* action -/

namespace BinaryTetrahedral.TetrahedralLinkFamily

/-- At n=1 the actual raw fiber product is the accepted C18 fiber product. -/
def rawEquivOne : subgroup 1 ≃* TetrahedralLink.subgroup := MulEquiv.refl _

/-- At n=1 the actual diagonal quotient is the accepted C18 effective group. -/
def effectiveEquivOne : Effective 1 ≃* TetrahedralLink.Effective := MulEquiv.refl _

/-- The equivalence respects the specified raw representatives. -/
@[simp] theorem effectiveEquivOne_mk (g : subgroup 1) :
    effectiveEquivOne (QuotientGroup.mk g) = QuotientGroup.mk (rawEquivOne g) := rfl

end BinaryTetrahedral.TetrahedralLinkFamily

namespace IndexTheory.SphericalCotangentDefect

/-- The family specializes to the same actual matrices, with the same orientation. -/
theorem tetrahedralLinkFamilyAction_one :
    tetrahedralLinkFamilyAction 1 = tetrahedralLinkedAction.comp
      BinaryTetrahedral.TetrahedralLinkFamily.effectiveEquivOne.toMonoidHom := rfl

end IndexTheory.SphericalCotangentDefect

namespace RicciFlow.EtaSignature

open IndexTheory.SphericalCotangentDefect

/-- Reuse the accepted n=1 computation by equality of actual matrix defects. -/
theorem tetrahedralLinkFamilyEta_one :
    tetrahedralLinkFamilyEta 1 (by decide) = 89 / 108 := by
  have h : (tetrahedralLinkFamilyEta 1 (by decide) : ℝ) = (89 / 108 : ℚ) := by
    rw [tetrahedralLinkFamilyEta_eq_cotangentDefect, tetrahedralLinkFamilyAction_one,
      cotangentDefect_comp_equiv, cotangentDefect_tetrahedralLinkedAction]
    norm_num
  exact_mod_cast h

end RicciFlow.EtaSignature
