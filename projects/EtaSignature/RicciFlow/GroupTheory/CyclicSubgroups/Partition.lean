/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.GroupTheory.CyclicSubgroups.Finite
import RicciFlow.GroupTheory.CyclicSubgroups.Sums

/-! # Relating generator fibers to the order partition inside each actual cyclic subgroup -/

namespace FiniteCyclicSubgroups

variable {G R : Type*} [Group G] [Fintype G] [DecidableEq G]

theorem card_powersCarrier (g : G) : (powersCarrier g).card = orderOf g := by
  calc
    (powersCarrier g).card = Fintype.card (powersCarrier g) := (Fintype.card_coe _).symm
    _ = Nat.card (powersCarrier g) := Nat.card_eq_fintype_card.symm
    _ = Nat.card (Subgroup.zpowers g) := Nat.card_congr (Set.equivOfEq (coe_powersCarrier g))
    _ = orderOf g := Nat.card_zpowers g

/-- An element generates an enumerated subgroup exactly when it belongs and has its full order. -/
theorem powersCarrier_eq_iff_mem_order (s : Finset G) (hs : s ∈ cyclicCarriers G) (g : G) :
    powersCarrier g = s ↔ g ∈ s ∧ orderOf g = s.card := by
  constructor
  · intro h
    constructor
    · rw [← h, mem_powersCarrier]
      exact Subgroup.mem_zpowers g
    · rw [← h, card_powersCarrier]
  · rintro ⟨hg, horder⟩
    apply Finset.coe_injective
    rw [coe_powersCarrier]
    change (Subgroup.zpowers g : Set G) = (carrierSubgroup s hs : Set G)
    apply congrArg (fun K : Subgroup G => (K : Set G))
    apply Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hg)
    rw [card_carrierSubgroup, Nat.card_zpowers, horder]

open scoped Classical in
/-- The generator fiber in the ambient group is the exact-order sum inside the actual subgroup. -/
theorem orderSum_carrierSubgroup [AddCommMonoid R]
    (s : Finset G) (hs : s ∈ cyclicCarriers G) (f : G → R) :
    orderSum (fun x : carrierSubgroup s hs => f (x : G)) s.card =
      ∑ g ∈ (Finset.univ.erase 1).filter (fun g => powersCarrier g = s), f g := by
  classical
  unfold orderSum
  apply Finset.sum_bij (fun (x : carrierSubgroup s hs) _ => (x : G))
  · intro x hx
    obtain ⟨hx₁, hxord⟩ := Finset.mem_filter.mp hx
    apply Finset.mem_filter.mpr
    constructor
    · have hxne : x ≠ 1 := by
        simpa only [Finset.mem_erase, Finset.mem_univ, and_true] using hx₁
      exact Finset.mem_erase.mpr ⟨fun hxone => hxne (Subtype.ext hxone), Finset.mem_univ _⟩
    · apply (powersCarrier_eq_iff_mem_order s hs x).mpr
      exact ⟨x.property, by simpa only [Subgroup.orderOf_coe] using hxord⟩
  · intro x _ y _ hxy
    exact Subtype.ext hxy
  · intro g hg
    obtain ⟨hg₁, hggen⟩ := Finset.mem_filter.mp hg
    obtain ⟨hgs, hgord⟩ := (powersCarrier_eq_iff_mem_order s hs g).mp hggen
    refine ⟨⟨g, hgs⟩, Finset.mem_filter.mpr ⟨?_, ?_⟩, rfl⟩
    · simpa only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq,
        Subtype.ext_iff, Subgroup.coe_one] using hg₁
    · exact (Subgroup.orderOf_coe (H := carrierSubgroup s hs) ⟨g, hgs⟩).symm.trans hgord
  · intro x _
    rfl

end FiniteCyclicSubgroups
