/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.GroupTheory.Quaternion.QuarticLink
import RicciFlow.GroupTheory.Quaternion.ParityLinkCard

/-! # Orders and diagonal intersections of quartic-linked groups -/

namespace QuaternionGroup.QuarticLink

private def discrepancy (m n : ℕ) (hn : Odd n) (u : (ZMod 4)ˣ) :
    Multiplicative (ZMod (4 * m)) × QuaternionGroup n →* Multiplicative (ZMod 4) :=
  (circleCharacter m).comp (MonoidHom.fst _ _) /
    (character n hn u).comp (MonoidHom.snd _ _)

private theorem discrepancy_ker (m n : ℕ) (hn : Odd n) (u : (ZMod 4)ˣ) :
    (discrepancy m n hn u).ker = subgroup m n hn u := by
  ext g
  change circleCharacter m g.1 / character n hn u g.2 = 1 ↔ _
  exact div_eq_one

private theorem discrepancy_surjective (m n : ℕ) (hn : Odd n) (u : (ZMod 4)ˣ) :
    Function.Surjective (discrepancy m n hn u) := by
  intro z
  refine ⟨(Multiplicative.ofAdd (z.toAdd.val : ZMod (4 * m)), 1), ?_⟩
  change circleCharacter m (Multiplicative.ofAdd (z.toAdd.val : ZMod (4 * m))) /
    character n hn u 1 = z
  rw [map_one, div_one]
  apply Multiplicative.toAdd.injective
  change (ZMod.castHom (dvd_mul_right 4 m) (ZMod 4)) (z.toAdd.val : ZMod (4 * m)) = z.toAdd
  rw [map_natCast, ZMod.natCast_zmod_val]

/-- Either quartic link has index four in the actual direct product. -/
theorem raw_card (m n : ℕ) [NeZero m] [NeZero n] (hn : Odd n) (u : (ZMod 4)ˣ) :
    Nat.card (subgroup m n hn u) = 4 * m * n := by
  have h := Subgroup.card_ker_mul_card_of_surjective (discrepancy_surjective m n hn u)
  rw [discrepancy_ker] at h
  simp only [Nat.card_eq_fintype_card, Fintype.card_prod,
    Fintype.card_multiplicative, ZMod.card, QuaternionGroup.card] at h
  apply Nat.eq_of_mul_eq_mul_right (by decide : 0 < 4)
  calc
    Nat.card (subgroup m n hn u) * 4 = (4 * m) * (4 * n) := by
      simpa only [Nat.card_eq_fintype_card] using h
    _ = (4 * m * n) * 4 := by ring

/-- The nontrivial diagonal lies in the quartic link exactly for odd left parameter. -/
theorem diagonal_mem_iff (m n : ℕ) (hn : Odd n) (u : (ZMod 4)ˣ) :
    (ParityLink.diagonal m n).val ∈ subgroup m n hn u ↔ Odd m := by
  change circleCharacter m (Multiplicative.ofAdd (2 * (m : ZMod (4 * m)))) =
    character n hn u (.a n) ↔ _
  rw [character_half]
  change Multiplicative.ofAdd ((ZMod.castHom (dvd_mul_right 4 m) (ZMod 4))
    (2 * (m : ZMod (4 * m)))) = Multiplicative.ofAdd 2 ↔ _
  rw [Multiplicative.ofAdd.injective.eq_iff, map_mul, map_ofNat, map_natCast]
  have hcast : ((2 * m : ℕ) : ZMod 4) = 2 * (m : ZMod 4) := by push_cast; rfl
  rw [← hcast]
  have heq := ZMod.natCast_eq_natCast_iff' (2 * m) 2 4
  norm_num only [Nat.cast_ofNat] at heq
  rw [heq, Nat.odd_iff]
  omega

/-- At every even parameter the actual diagonal intersection is trivial. -/
theorem centralKernel_eq_bot_even (m n : ℕ) (hm : Even m) (hn : Odd n)
    (u : (ZMod 4)ˣ) : centralKernel m n hn u = ⊥ := by
  apply le_antisymm _ bot_le
  intro g hg
  rw [mem_centralKernel_iff] at hg
  change g = 1
  rcases hg with hg | hg
  · exact Subtype.ext hg
  · have hd : (ParityLink.diagonal m n).val ∈ subgroup m n hn u := by
      simpa only [hg, ParityLink.diagonal, Nat.cast_mul, Nat.cast_ofNat] using g.property
    exact ((Nat.not_odd_iff_even.mpr hm) ((diagonal_mem_iff m n hn u).mp hd)).elim

/-- At every odd parameter the actual diagonal intersection has order two. -/
theorem centralKernel_card_odd (m n : ℕ) [NeZero n] (hm : Odd m) (hn : Odd n)
    (u : (ZMod 4)ˣ) : Nat.card (centralKernel m n hn u) = 2 := by
  let d : subgroup m n hn u :=
    ⟨(ParityLink.diagonal m n).val, (diagonal_mem_iff m n hn u).mpr hm⟩
  have hne : d ≠ 1 := by
    intro h
    apply ParityLink.diagonal_ne_one m n
    exact congrArg (inclusion m n hn u) h
  have he : (centralKernel m n hn u : Set (subgroup m n hn u)) = {1, d} := by
    ext g
    change g ∈ centralKernel m n hn u ↔ g ∈ ({1, d} : Set _)
    rw [mem_centralKernel_iff]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Subtype.ext_iff]
    rfl
  change (centralKernel m n hn u : Set (subgroup m n hn u)).ncard = 2
  rw [he]
  exact Set.ncard_pair hne.symm

/-- The effective order in the even branch, with no coprimality or freeness assumption. -/
theorem effective_card_even (m n : ℕ) [NeZero m] [NeZero n] (hm : Even m)
    (hn : Odd n) (u : (ZMod 4)ˣ) : Nat.card (Effective m n hn u) = 4 * m * n := by
  rw [Nat.card_congr (QuotientGroup.quotientMulEquivOfEq
    (centralKernel_eq_bot_even m n hm hn u)).toEquiv,
    Nat.card_congr QuotientGroup.quotientBot.toEquiv, raw_card]

/-- The effective order in the odd branch. -/
theorem effective_card_odd (m n : ℕ) [NeZero m] [NeZero n] (hm : Odd m)
    (hn : Odd n) (u : (ZMod 4)ˣ) : Nat.card (Effective m n hn u) = 2 * m * n := by
  have h := Subgroup.card_eq_card_quotient_mul_card_subgroup (centralKernel m n hn u)
  rw [raw_card, centralKernel_card_odd m n hm hn u] at h
  apply Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2)
  calc
    Nat.card (Effective m n hn u) * 2 = 4 * m * n := h.symm
    _ = (2 * m * n) * 2 := by ring

end QuaternionGroup.QuarticLink
