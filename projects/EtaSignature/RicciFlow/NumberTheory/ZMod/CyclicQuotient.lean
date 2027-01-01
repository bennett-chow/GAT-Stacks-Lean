/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.NumberTheory.ZMod.Characters
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-! # Generator-normalized quotients of cyclic residue groups

The quotient identification sends the image of the actual residue generator to
one. Consequently the quotient map is the canonical residue reduction, without
changing the coordinates of the source cyclic group. The equivalence is theorem
data and is not an executable choice of a finite subgroup presentation.
-/

namespace ZMod

variable {n : ℕ} (K : Subgroup (Multiplicative (ZMod n)))

private theorem quotient_mem_zpowers (x : Multiplicative (ZMod n) ⧸ K) :
    x ∈ Subgroup.zpowers (QuotientGroup.mk' K (Multiplicative.ofAdd 1)) := by
  induction x using QuotientGroup.induction_on with
  | H a =>
    obtain ⟨j, hj⟩ := ZMod.intCast_surjective a.toAdd
    refine ⟨j, ?_⟩
    change (QuotientGroup.mk' K (Multiplicative.ofAdd 1)) ^ j = QuotientGroup.mk' K a
    rw [← map_zpow]
    congr 1
    apply Multiplicative.toAdd.injective
    simpa only [toAdd_zpow, toAdd_ofAdd, zsmul_one] using hj

/-- Identify the quotient using the image of the specified residue generator. -/
noncomputable def quotientGeneratorEquiv :
    Multiplicative (ZMod (Nat.card (Multiplicative (ZMod n) ⧸ K))) ≃*
      Multiplicative (ZMod n) ⧸ K :=
  zmodMulEquivOfGenerator (quotient_mem_zpowers K) rfl

/-- The quotient identification has the prescribed generator equation. -/
@[simp] theorem quotientGeneratorEquiv_one :
    quotientGeneratorEquiv K (Multiplicative.ofAdd 1) =
      QuotientGroup.mk' K (Multiplicative.ofAdd 1) :=
  zmodMulEquivOfGenerator_apply_ofAdd_one _ _

/-- The quotient order divides the source modulus, including modulus zero. -/
theorem quotient_card_dvd : Nat.card (Multiplicative (ZMod n) ⧸ K) ∣ n :=
  dvd_of_surjective_characterHom
    ((quotientGeneratorEquiv K).symm.toMonoidHom.comp (QuotientGroup.mk' K))
    ((quotientGeneratorEquiv K).symm.surjective.comp (QuotientGroup.mk'_surjective K))

/-- In normalized coordinates the actual quotient map is canonical reduction. -/
theorem quotientGeneratorEquiv_symm_mk (a : Multiplicative (ZMod n)) :
    (quotientGeneratorEquiv K).symm (QuotientGroup.mk' K a) =
      (ZMod.castHom (quotient_card_dvd K)
        (ZMod (Nat.card (Multiplicative (ZMod n) ⧸ K)))).toAddMonoidHom.toMultiplicative a := by
  have h : (quotientGeneratorEquiv K).symm.toMonoidHom.comp (QuotientGroup.mk' K) =
      (ZMod.castHom (quotient_card_dvd K)
        (ZMod (Nat.card (Multiplicative (ZMod n) ⧸ K)))).toAddMonoidHom.toMultiplicative := by
    apply characterHom_ext
    change (quotientGeneratorEquiv K).symm (QuotientGroup.mk' K (Multiplicative.ofAdd 1)) = _
    rw [← quotientGeneratorEquiv_one, MulEquiv.symm_apply_apply]
    change Multiplicative.ofAdd 1 = Multiplicative.ofAdd
      (ZMod.castHom (quotient_card_dvd K) (ZMod (Nat.card (Multiplicative (ZMod n) ⧸ K))) 1)
    exact congrArg Multiplicative.ofAdd
      (map_one (ZMod.castHom (quotient_card_dvd K)
        (ZMod (Nat.card (Multiplicative (ZMod n) ⧸ K))))).symm
  exact DFunLike.congr_fun h a

end ZMod
