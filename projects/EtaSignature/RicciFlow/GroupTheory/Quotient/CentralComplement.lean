/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! # Computable representatives for a complement to a central sign -/

namespace Subgroup.CentralComplement

variable {G : Type*} [Group G] (H K : Subgroup G) [K.Normal]
  [DecidablePred (fun g : G => g ∈ H)] (z : G)
  (hz : z ∉ H) (hK : ∀ g : G, g ∈ K ↔ g = 1 ∨ g = z)
  (hcover : ∀ g : G, g ∈ H ∨ g * z ∈ H)

private def correction (g : G) : H :=
  if hg : g ∈ H then ⟨g, hg⟩ else ⟨g * z, (hcover g).resolve_left hg⟩

omit [DecidablePred (fun g : G => g ∈ H)] in
include hz hK in
private theorem inclusion_injective :
    Function.Injective ((QuotientGroup.mk' K).comp H.subtype) := by
  apply (MonoidHom.ker_eq_bot_iff _).mp
  apply bot_unique
  intro g hg
  change g = 1
  have hgK : (g : G) ∈ K := (QuotientGroup.eq_one_iff (g : G)).mp hg
  rcases (hK g).mp hgK with h | h
  · exact Subtype.ext h
  · exact False.elim (hz (h ▸ g.property))

include hK in
private theorem correction_mk (g : G) :
    QuotientGroup.mk' K (correction H z hcover g : G) = QuotientGroup.mk' K g := by
  unfold correction
  split_ifs with hg
  · rfl
  · change QuotientGroup.mk' K (g * z) = QuotientGroup.mk' K g
    have hzK : QuotientGroup.mk' K z = 1 :=
      (QuotientGroup.eq_one_iff z).mpr ((hK z).mpr (Or.inr rfl))
    rw [map_mul, hzK, mul_one]

private def quotientCorrection : G ⧸ K → H :=
  Quotient.lift (correction H z hcover) fun a b hab => by
    apply inclusion_injective H K z hz hK
    exact (correction_mk H K z hK hcover a).trans
      ((Quotient.sound hab).trans (correction_mk H K z hK hcover b).symm)

/-- The quotient by a specified central sign has computable representatives in
its complement: retain a member of `H`, otherwise multiply by the sign. -/
def quotientEquiv : G ⧸ K ≃* H :=
  (show H ≃* G ⧸ K from
    { toFun := (QuotientGroup.mk' K).comp H.subtype
      invFun := quotientCorrection H K z hz hK hcover
      left_inv := by
        intro g
        change correction H z hcover (g : G) = g
        simp only [correction, dite_eq_left g.property]
      right_inv := by
        intro g
        induction g using QuotientGroup.induction_on with
        | H g => exact correction_mk H K z hK hcover g
      map_mul' := ((QuotientGroup.mk' K).comp H.subtype).map_mul }).symm

/-- The representative formula exposes the executable central correction. -/
theorem quotientEquiv_apply_mk (g : G) :
    (quotientEquiv H K z hz hK hcover (QuotientGroup.mk g) : G) =
      if g ∈ H then g else g * z := by
  change (correction H z hcover g : G) = _
  unfold correction
  split_ifs <;> rfl

/-- The inverse sends a complement element to its original quotient class. -/
@[simp] theorem quotientEquiv_symm_apply (g : H) :
    (quotientEquiv H K z hz hK hcover).symm g = QuotientGroup.mk (g : G) := rfl

end Subgroup.CentralComplement
