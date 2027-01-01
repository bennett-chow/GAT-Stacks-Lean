/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.GroupTheory.Quaternion.TetrahedralLinkFamilyEnumeration
import Mathlib.GroupTheory.Index

/-! # Cardinalities of the general cubic-linked tetrahedral quotient -/

namespace BinaryTetrahedral.TetrahedralLinkFamily

private def discrepancy (n : ℕ) :
    Multiplicative (ZMod (18 * n)) × Group →* Multiplicative (ZMod 3) :=
  (circleCharacter n).comp (MonoidHom.fst _ _) /
    cubicCharacter.comp (MonoidHom.snd _ _)

private theorem discrepancy_ker (n : ℕ) : (discrepancy n).ker = subgroup n := by
  ext g
  change circleCharacter n g.1 / cubicCharacter g.2 = 1 ↔
    circleCharacter n g.1 = cubicCharacter g.2
  exact div_eq_one

private theorem discrepancy_surjective (n : ℕ) : Function.Surjective (discrepancy n) := by
  intro z
  obtain ⟨q, hq⟩ := cubicCharacter_surjective z⁻¹
  refine ⟨(1, q), ?_⟩
  change circleCharacter n 1 / cubicCharacter q = z
  rw [map_one, hq, one_div, inv_inv]

/-- The actual cubic fiber product has order 144n. -/
theorem raw_card (n : ℕ) [NeZero n] : Nat.card (subgroup n) = 144 * n := by
  have h := Subgroup.card_ker_mul_card_of_surjective (discrepancy_surjective n)
  rw [discrepancy_ker] at h
  simp only [Nat.card_eq_fintype_card, Fintype.card_prod,
    Fintype.card_multiplicative, ZMod.card, BinaryTetrahedral.card] at h
  apply Nat.eq_of_mul_eq_mul_right (by decide : 0 < 3)
  calc
    Nat.card (subgroup n) * 3 = (18 * n) * 24 := by
      simpa only [Nat.card_eq_fintype_card] using h
    _ = (144 * n) * 3 := by ring

/-- The specified diagonal subgroup contains precisely the two shared signs. -/
theorem centralKernel_card (n : ℕ) : Nat.card (centralKernel n) = 2 := by
  change ({(1 : subgroup n), diagonal n} : Set (subgroup n)).ncard = 2
  exact Set.ncard_pair (diagonal_ne_one n).symm

/-- The actual effective quotient has order 72n. -/
theorem effective_card (n : ℕ) [NeZero n] : Nat.card (Effective n) = 72 * n := by
  have h := Subgroup.card_eq_card_quotient_mul_card_subgroup (centralKernel n)
  rw [raw_card, centralKernel_card] at h
  apply Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2)
  calc
    Nat.card (Effective n) * 2 = 144 * n := h.symm
    _ = (72 * n) * 2 := by ring

end BinaryTetrahedral.TetrahedralLinkFamily
