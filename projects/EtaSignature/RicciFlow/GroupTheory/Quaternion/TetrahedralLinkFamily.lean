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

The raw group is the actual fiber product in `C(18n) × T*` for the two characters
into `C3`. Its effective group is the standard quotient by the shared central sign.
-/

namespace BinaryTetrahedral.TetrahedralLinkFamily

/-- The cubic character of the specified left cyclic factor. -/
def circleCharacter (n : ℕ) : Multiplicative (ZMod (18 * n)) →* Multiplicative (ZMod 3) :=
  (ZMod.castHom (by omega : 3 ∣ 18 * n) (ZMod 3)).toAddMonoidHom.toMultiplicative

/-- The actual fiber product of the two fixed cubic characters. -/
def subgroup (n : ℕ) : Subgroup (Multiplicative (ZMod (18 * n)) × Group) :=
  ((circleCharacter n).comp (MonoidHom.fst _ _)).eqLocus
    (cubicCharacter.comp (MonoidHom.snd _ _))

instance decidableMem (n : ℕ) :
    DecidablePred (fun g : Multiplicative (ZMod (18 * n)) × Group => g ∈ subgroup n) :=
  fun g => inferInstanceAs (Decidable (circleCharacter n g.1 = cubicCharacter g.2))

/-- The shared negative quaternion sign before taking the effective quotient. -/
def diagonal (n : ℕ) : subgroup n :=
  ⟨(Multiplicative.ofAdd (9 * n : ZMod (18 * n)), centralSign), by
    change Multiplicative.ofAdd
      (ZMod.castHom (by omega : 3 ∣ 18 * n) (ZMod 3) (9 * n : ZMod (18 * n))) =
      cubicCharacter centralSign
    rw [map_mul, map_ofNat]
    have h9 : (9 : ZMod 3) = 0 := by decide
    rw [h9, zero_mul]
    decide +kernel⟩

theorem diagonal_mul_self (n : ℕ) : diagonal n * diagonal n = 1 := by
  apply Subtype.ext
  apply Prod.ext
  · change Multiplicative.ofAdd ((9 * n : ZMod (18 * n)) + 9 * n) = Multiplicative.ofAdd 0
    apply congrArg Multiplicative.ofAdd
    calc
      _ = ((18 * n : ℕ) : ZMod (18 * n)) := by push_cast; ring
      _ = 0 := ZMod.natCast_self _
  · change centralSign * centralSign = 1
    simpa only [pow_two] using centralSign_sq

theorem diagonal_ne_one (n : ℕ) : diagonal n ≠ 1 := by
  intro h
  have hq := congrArg (fun g : subgroup n => g.val.2) h
  exact (by decide +kernel : centralSign ≠ 1) hq

/-- The diagonal sign is central in the actual fiber product. -/
theorem diagonal_central (n : ℕ) (g : subgroup n) : g * diagonal n = diagonal n * g := by
  apply Subtype.ext
  apply Prod.ext
  · exact mul_comm _ _
  · exact (centralSign_commute g.val.2).eq.symm

/-- The explicit diagonal subgroup, with a finite rational membership test. -/
def centralKernel (n : ℕ) : Subgroup (subgroup n) where
  carrier := {g | g = 1 ∨ g = diagonal n}
  one_mem' := Or.inl rfl
  mul_mem' := by
    rintro a b (rfl | rfl) (rfl | rfl) <;> simp [diagonal_mul_self]
  inv_mem' := by
    rintro a (rfl | rfl)
    · exact Or.inl inv_one
    · exact Or.inr (inv_eq_of_mul_eq_one_left (diagonal_mul_self n))

instance decidableMemCentralKernel (n : ℕ) :
    DecidablePred (fun g : subgroup n => g ∈ centralKernel n) :=
  fun g => inferInstanceAs (Decidable (g = 1 ∨ g = diagonal n))

instance centralKernel_normal (n : ℕ) : (centralKernel n).Normal := by
  apply Subgroup.normal_of_le_center
  rintro a (rfl | rfl)
  · exact Subgroup.one_mem _
  · exact Subgroup.mem_center_iff.mpr (diagonal_central n)

open scoped Quaternion

private theorem coordinateRelation_iff (n : ℕ) (a b : subgroup n) :
    (a = b ∨ (b.val.1 = a.val.1 * Multiplicative.ofAdd (9 * n : ZMod (18 * n)) ∧
      (b.val.2.val : ℍ[ℚ]) = -(a.val.2.val : ℍ[ℚ]))) ↔
      QuotientGroup.leftRel (centralKernel n) a b := by
  rw [QuotientGroup.leftRel_apply]
  change _ ↔ (a⁻¹ * b = 1 ∨ a⁻¹ * b = diagonal n)
  rw [inv_mul_eq_one, inv_mul_eq_iff_eq_mul]
  apply or_congr_right
  rw [Subtype.ext_iff, Prod.ext_iff, Subtype.ext_iff, Subtype.ext_iff]
  change _ ↔ (_ ∧ (b.val.2.val : ℍ[ℚ]) = (a.val.2.val : ℍ[ℚ]) * (-1))
  rw [mul_neg_one]
  rfl

/-- Quotient equality is tested by equality or the coordinate sign change.
This proves the same canonical relation while avoiding quaternion products at runtime. -/
instance (priority := 2000) decidableRelCentralKernel (n : ℕ) :
    DecidableRel (QuotientGroup.leftRel (centralKernel n)).r := by
  letI : DecidableEq ℍ[ℚ] := (Quaternion.equivProd ℚ).decidableEq
  exact fun a b => decidable_of_iff
    (a = b ∨ (b.val.1 = a.val.1 * Multiplicative.ofAdd (9 * n : ZMod (18 * n)) ∧
      (b.val.2.val : ℍ[ℚ]) = -(a.val.2.val : ℍ[ℚ]))) (coordinateRelation_iff n a b)

/-- The standard effective quotient by the explicitly specified diagonal subgroup. -/
abbrev Effective (n : ℕ) := subgroup n ⧸ centralKernel n

/-- Equality uses the explicit finite quotient relation without opaque proof casts. -/
instance (priority := 2000) decidableEqEffective (n : ℕ) : DecidableEq (Effective n) :=
  @Quotient.decidableEq _ (QuotientGroup.leftRel (centralKernel n)) (decidableRelCentralKernel n)

end BinaryTetrahedral.TetrahedralLinkFamily
