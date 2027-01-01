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
import Mathlib.GroupTheory.Index

/-! # The broader cubic-linked cyclic and binary tetrahedral group

The raw group is the actual fiber product in `C(6m) × T*` for the two characters
into `C3`. Its effective group is the standard quotient by the shared central sign.
-/

namespace BinaryTetrahedral.CubicLink

/-- The cubic character of the specified left cyclic factor. -/
def circleCharacter (m : ℕ) : Multiplicative (ZMod (6 * m)) →* Multiplicative (ZMod 3) :=
  (ZMod.castHom (by omega : 3 ∣ 6 * m) (ZMod 3)).toAddMonoidHom.toMultiplicative

/-- The actual fiber product of the two fixed cubic characters. -/
def subgroup (m : ℕ) : Subgroup (Multiplicative (ZMod (6 * m)) × Group) :=
  ((circleCharacter m).comp (MonoidHom.fst _ _)).eqLocus
    (cubicCharacter.comp (MonoidHom.snd _ _))

instance decidableMem (m : ℕ) :
    DecidablePred (fun g : Multiplicative (ZMod (6 * m)) × Group => g ∈ subgroup m) :=
  fun g => inferInstanceAs (Decidable (circleCharacter m g.1 = cubicCharacter g.2))

/-- The shared negative quaternion sign before taking the effective quotient. -/
def diagonal (m : ℕ) : subgroup m :=
  ⟨(Multiplicative.ofAdd (3 * m : ZMod (6 * m)), centralSign), by
    change Multiplicative.ofAdd
      (ZMod.castHom (by omega : 3 ∣ 6 * m) (ZMod 3) (3 * m : ZMod (6 * m))) =
      cubicCharacter centralSign
    rw [map_mul, map_ofNat]
    have h3 : (3 : ZMod 3) = 0 := by decide
    rw [h3, zero_mul]
    decide +kernel⟩

theorem diagonal_mul_self (m : ℕ) : diagonal m * diagonal m = 1 := by
  apply Subtype.ext
  apply Prod.ext
  · change Multiplicative.ofAdd ((3 * m : ZMod (6 * m)) + 3 * m) = Multiplicative.ofAdd 0
    apply congrArg Multiplicative.ofAdd
    calc
      _ = ((6 * m : ℕ) : ZMod (6 * m)) := by push_cast; ring
      _ = 0 := ZMod.natCast_self _
  · change centralSign * centralSign = 1
    simpa only [pow_two] using centralSign_sq

theorem diagonal_ne_one (m : ℕ) : diagonal m ≠ 1 := by
  intro h
  have hq := congrArg (fun g : subgroup m => g.val.2) h
  exact (by decide +kernel : centralSign ≠ 1) hq

/-- The diagonal sign is central in the actual fiber product. -/
theorem diagonal_central (m : ℕ) (g : subgroup m) : g * diagonal m = diagonal m * g := by
  apply Subtype.ext
  apply Prod.ext
  · exact mul_comm _ _
  · exact (centralSign_commute g.val.2).eq.symm

/-- The explicit diagonal subgroup, with a finite rational membership test. -/
def centralKernel (m : ℕ) : Subgroup (subgroup m) where
  carrier := {g | g = 1 ∨ g = diagonal m}
  one_mem' := Or.inl rfl
  mul_mem' := by
    rintro a b (rfl | rfl) (rfl | rfl) <;> simp [diagonal_mul_self]
  inv_mem' := by
    rintro a (rfl | rfl)
    · exact Or.inl inv_one
    · exact Or.inr (inv_eq_of_mul_eq_one_left (diagonal_mul_self m))

instance decidableMemCentralKernel (m : ℕ) :
    DecidablePred (fun g : subgroup m => g ∈ centralKernel m) :=
  fun g => inferInstanceAs (Decidable (g = 1 ∨ g = diagonal m))

instance centralKernel_normal (m : ℕ) : (centralKernel m).Normal := by
  apply Subgroup.normal_of_le_center
  rintro a (rfl | rfl)
  · exact Subgroup.one_mem _
  · exact Subgroup.mem_center_iff.mpr (diagonal_central m)

/-- The actual quotient by the diagonal pair of negative units. -/
abbrev Effective (m : ℕ) := subgroup m ⧸ centralKernel m

private def discrepancy (m : ℕ) :
    Multiplicative (ZMod (6 * m)) × Group →* Multiplicative (ZMod 3) :=
  (circleCharacter m).comp (MonoidHom.fst _ _) /
    cubicCharacter.comp (MonoidHom.snd _ _)

private theorem discrepancy_ker (m : ℕ) : (discrepancy m).ker = subgroup m := by
  ext g
  change circleCharacter m g.1 / cubicCharacter g.2 = 1 ↔
    circleCharacter m g.1 = cubicCharacter g.2
  exact div_eq_one

private theorem discrepancy_surjective (m : ℕ) : Function.Surjective (discrepancy m) := by
  intro z
  obtain ⟨q, hq⟩ := cubicCharacter_surjective z⁻¹
  refine ⟨(1, q), ?_⟩
  change circleCharacter m 1 / cubicCharacter q = z
  rw [map_one, hq, one_div, inv_inv]

/-- The actual cubic fiber product has order 48m. -/
theorem raw_card (m : ℕ) [NeZero m] : Nat.card (subgroup m) = 48 * m := by
  have h := Subgroup.card_ker_mul_card_of_surjective (discrepancy_surjective m)
  rw [discrepancy_ker] at h
  simp only [Nat.card_eq_fintype_card, Fintype.card_prod,
    Fintype.card_multiplicative, ZMod.card, BinaryTetrahedral.card] at h
  apply Nat.eq_of_mul_eq_mul_right (by decide : 0 < 3)
  calc
    Nat.card (subgroup m) * 3 = (6 * m) * 24 := by
      simpa only [Nat.card_eq_fintype_card] using h
    _ = (48 * m) * 3 := by ring

/-- The specified diagonal subgroup contains precisely the two shared signs. -/
theorem centralKernel_card (m : ℕ) : Nat.card (centralKernel m) = 2 := by
  change ({(1 : subgroup m), diagonal m} : Set (subgroup m)).ncard = 2
  exact Set.ncard_pair (diagonal_ne_one m).symm

/-- The actual effective quotient has order 24m. -/
theorem effective_card (m : ℕ) [NeZero m] : Nat.card (Effective m) = 24 * m := by
  have h := Subgroup.card_eq_card_quotient_mul_card_subgroup (centralKernel m)
  rw [raw_card, centralKernel_card] at h
  apply Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2)
  calc
    Nat.card (Effective m) * 2 = 48 * m := h.symm
    _ = (24 * m) * 2 := by ring

end BinaryTetrahedral.CubicLink
