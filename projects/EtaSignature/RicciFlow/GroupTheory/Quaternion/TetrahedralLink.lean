/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.GroupTheory.Quaternion.BinaryTetrahedralCharacter
import RicciFlow.GroupTheory.Quaternion.BinaryTetrahedralCenter
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.Subgroup.Center

/-! # The cubic-linked cyclic and binary tetrahedral group

The raw group is the actual fiber product in `C18 × T*` for the two characters
into `C3`. Its effective group is the standard quotient by the shared central sign.
-/

namespace BinaryTetrahedral.TetrahedralLink

/-- The cubic character of the specified left cyclic factor. -/
def circleCharacter : Multiplicative (ZMod 18) →* Multiplicative (ZMod 3) :=
  (ZMod.castHom (by decide : 3 ∣ 18) (ZMod 3)).toAddMonoidHom.toMultiplicative

/-- The actual fiber product of the two fixed cubic characters. -/
def subgroup : Subgroup (Multiplicative (ZMod 18) × Group) :=
  (circleCharacter.comp (MonoidHom.fst _ _)).eqLocus
    (cubicCharacter.comp (MonoidHom.snd _ _))

instance decidableMem :
    DecidablePred (fun g : Multiplicative (ZMod 18) × Group => g ∈ subgroup) :=
  fun g => inferInstanceAs (Decidable (circleCharacter g.1 = cubicCharacter g.2))

/-- The shared negative quaternion sign before taking the effective quotient. -/
def diagonal : subgroup :=
  ⟨(Multiplicative.ofAdd (9 : ZMod 18), centralSign), by decide +kernel⟩

theorem diagonal_mul_self : diagonal * diagonal = 1 := by decide +kernel

theorem diagonal_ne_one : diagonal ≠ 1 := by decide +kernel

/-- The diagonal sign is central in the actual fiber product. -/
theorem diagonal_central (g : subgroup) : g * diagonal = diagonal * g := by
  apply Subtype.ext
  apply Prod.ext
  · exact mul_comm _ _
  · exact (centralSign_commute g.val.2).eq.symm

/-- The explicit diagonal subgroup, with a finite rational membership test. -/
def centralKernel : Subgroup subgroup where
  carrier := {g | g = 1 ∨ g = diagonal}
  one_mem' := Or.inl rfl
  mul_mem' := by
    rintro a b (rfl | rfl) (rfl | rfl) <;> simp [diagonal_mul_self]
  inv_mem' := by
    rintro a (rfl | rfl)
    · exact Or.inl inv_one
    · exact Or.inr (inv_eq_of_mul_eq_one_left diagonal_mul_self)

instance decidableMemCentralKernel : DecidablePred (fun g : subgroup => g ∈ centralKernel) :=
  fun g => inferInstanceAs (Decidable (g = 1 ∨ g = diagonal))

instance centralKernel_normal : centralKernel.Normal := by
  apply Subgroup.normal_of_le_center
  rintro a (rfl | rfl)
  · exact Subgroup.one_mem _
  · exact Subgroup.mem_center_iff.mpr diagonal_central

/-- Transparent decisions preserve kernel reduction on this standard quotient. -/
instance (priority := 2000) decidableRelCentralKernel :
    DecidableRel (QuotientGroup.leftRel centralKernel).r :=
  fun a b => decidable_of_iff (a⁻¹ * b ∈ centralKernel) QuotientGroup.leftRel_apply.symm

/-- The standard effective quotient by the explicitly specified diagonal subgroup. -/
abbrev Effective := subgroup ⧸ centralKernel

/-- Equality uses the explicit finite quotient relation without opaque proof casts. -/
instance (priority := 2000) decidableEqEffective : DecidableEq Effective :=
  @Quotient.decidableEq _ (QuotientGroup.leftRel centralKernel) decidableRelCentralKernel

end BinaryTetrahedral.TetrahedralLink
