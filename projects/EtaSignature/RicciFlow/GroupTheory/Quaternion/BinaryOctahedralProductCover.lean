/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.GroupTheory.Quaternion.BinaryOctahedralCover

/-! # The actual cyclic cover of coprime circle–octahedral products -/

namespace BinaryOctahedral

/-- The preimage of a specified right subgroup under the product projection. -/
def circlePreimage (m : ℕ) (H : Subgroup Group) :
    Subgroup (Multiplicative (ZMod m) × Group) :=
  (⊤ : Subgroup (Multiplicative (ZMod m))).prod H

/-- The circle preimage has the product order. -/
theorem circlePreimage_card (m : ℕ) [NeZero m] (H : Subgroup Group) :
    Nat.card (circlePreimage m H) = m * Nat.card H := by
  unfold circlePreimage
  rw [Nat.card_congr (Subgroup.prodEquiv (⊤ : Subgroup (Multiplicative (ZMod m))) H).toEquiv,
    Nat.card_prod, Subgroup.card_top, Nat.card_eq_fintype_card]
  simp

/-- A cyclic right subgroup stays cyclic after adjoining a coprime circle. -/
theorem circlePreimage_isCyclic (m : ℕ) [NeZero m] (H : Subgroup Group) [IsCyclic H]
    (hcop : m.Coprime 48) : IsCyclic (circlePreimage m H) := by
  have ht : IsCyclic (⊤ : Subgroup (Multiplicative (ZMod m))) :=
    Subgroup.topEquiv.isCyclic.mpr inferInstance
  have hd : Nat.card H ∣ 48 := by
    simpa only [Nat.card_eq_fintype_card, card] using H.card_subgroup_dvd_card
  unfold circlePreimage
  rw [(Subgroup.prodEquiv (⊤ : Subgroup (Multiplicative (ZMod m))) H).isCyclic]
  apply Group.isCyclic_prod_iff.mpr
  refine ⟨ht, inferInstance, ?_⟩
  rw [Subgroup.card_top, Nat.card_eq_fintype_card]
  simpa using hcop.of_dvd_right hd

/-- The common subgroup is contained in each product cover member. -/
theorem circlePreimage_center_le (m : ℕ) (i : Fin 13) :
    circlePreimage m coverCenter ≤ circlePreimage m (coverSubgroup i) := by
  intro g hg
  exact ⟨hg.1, coverCenter_le i hg.2⟩

/-- Distinct product cover members meet in the circle times the two signs. -/
theorem circlePreimage_cover_inf (m : ℕ) (i j : Fin 13) (hij : i ≠ j) :
    circlePreimage m (coverSubgroup i) ⊓ circlePreimage m (coverSubgroup j) =
      circlePreimage m coverCenter := by
  ext g
  change ((True ∧ g.2 ∈ coverSubgroup i) ∧ (True ∧ g.2 ∈ coverSubgroup j)) ↔
    (True ∧ g.2 ∈ coverCenter)
  rw [← coverSubgroup_inf i j hij]
  simp only [Subgroup.mem_inf, true_and]

/-- Every product element belongs to the indexed cover. -/
theorem mem_circlePreimage_cover (m : ℕ) (g : Multiplicative (ZMod m) × Group) :
    ∃ i : Fin 13, g ∈ circlePreimage m (coverSubgroup i) := by
  obtain ⟨i, hi⟩ := mem_coverSubgroup g.2
  exact ⟨i, ⟨Subgroup.mem_top _, hi⟩⟩

end BinaryOctahedral
