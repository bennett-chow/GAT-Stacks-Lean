/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.GroupTheory.CyclicSubgroups.Partition
import RicciFlow.GroupTheory.OrderOf.Computable
import Mathlib.Tactic.FieldSimp

/-! # Counting distinct cyclic carriers through their generator fibers -/

namespace FiniteCyclicSubgroups

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-- A distinct nontrivial cyclic carrier has exactly phi(card) generators. -/
theorem card_generatorFiber (s : Finset G) (hs : s ∈ cyclicCarriers G) :
    ((Finset.univ.erase 1).filter (fun g => powersCarrier g = s)).card = s.card.totient := by
  classical
  have hc1 : s.card ≠ 1 := by
    obtain ⟨g, hg, rfl⟩ := (mem_cyclicCarriers s).mp hs
    rw [card_powersCarrier]
    exact fun h => hg (orderOf_eq_one_iff.mp h)
  have hf : ((Finset.univ.erase 1).filter
      (fun x : carrierSubgroup s hs => orderOf x = s.card)) =
      Finset.univ.filter (fun x : carrierSubgroup s hs => orderOf x = s.card) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
    constructor
    · exact And.right
    · intro hx
      refine ⟨?_, hx⟩
      intro h
      apply hc1
      simpa only [h, orderOf_one] using hx.symm
  have he : ((Finset.univ.erase 1).filter
      (fun x : carrierSubgroup s hs => orderOf x = s.card)).card =
      ((Finset.univ.erase 1).filter (fun g => powersCarrier g = s)).card := by
    apply Finset.card_bij (fun (x : carrierSubgroup s hs) _ => (x : G))
    · intro x hx
      obtain ⟨hx1, hxord⟩ := Finset.mem_filter.mp hx
      apply Finset.mem_filter.mpr
      constructor
      · have hxne : x ≠ 1 := (Finset.mem_erase.mp hx1).1
        exact Finset.mem_erase.mpr ⟨fun h => hxne (Subtype.ext h), Finset.mem_univ _⟩
      · apply (powersCarrier_eq_iff_mem_order s hs x).mpr
        exact ⟨x.property, by simpa only [Subgroup.orderOf_coe] using hxord⟩
    · intro x _ y _ h
      exact Subtype.ext h
    · intro g hg
      obtain ⟨hg1, hggen⟩ := Finset.mem_filter.mp hg
      obtain ⟨hgs, hgord⟩ := (powersCarrier_eq_iff_mem_order s hs g).mp hggen
      refine ⟨⟨g, hgs⟩, Finset.mem_filter.mpr ⟨?_, ?_⟩, rfl⟩
      · simpa only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq,
          Subtype.ext_iff, Subgroup.coe_one] using hg1
      · exact (Subgroup.orderOf_coe (H := carrierSubgroup s hs) ⟨g, hgs⟩).symm.trans hgord
  rw [hf] at he
  rw [IsCyclic.card_orderOf_eq_totient (by
    rw [← Nat.card_eq_fintype_card, card_carrierSubgroup])] at he
  exact he.symm

/-- Dividing each element's contribution by the number of generators counts
 each distinct cyclic subgroup exactly once. -/
theorem sum_card_eq_sum_order_div_totient (f : ℕ → ℚ) :
    ∑ s ∈ cyclicCarriers G, f s.card =
      ∑ g ∈ (Finset.univ.erase 1 : Finset G),
        f (FiniteGroup.computableOrder g) / (FiniteGroup.computableOrder g).totient := by
  classical
  rw [← sum_generator_fibers]
  apply Finset.sum_congr rfl
  intro s hs
  have hc : (s.card.totient : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (card_pos s hs)).ne'
  have he : ∑ g ∈ (Finset.univ.erase 1).filter (fun g => powersCarrier g = s),
      f (FiniteGroup.computableOrder g) / (FiniteGroup.computableOrder g).totient =
      ∑ _g ∈ (Finset.univ.erase 1).filter (fun g => powersCarrier g = s),
        f s.card / s.card.totient := by
    apply Finset.sum_congr rfl
    intro g hg
    have hg' := (Finset.mem_filter.mp hg).2
    rw [FiniteGroup.computableOrder_eq_orderOf, ← card_powersCarrier, hg']
  rw [he, Finset.sum_const, nsmul_eq_mul, card_generatorFiber s hs]
  field_simp

/-- The number of distinct nontrivial cyclic subgroups is the sum of reciprocal
 generator counts over all nonidentity elements. -/
theorem card_cyclicCarriers_eq_sum_inv_totient :
    ((cyclicCarriers G).card : ℚ) =
      (((Finset.univ.erase 1 : Finset G).val.map FiniteGroup.computableOrder).map
        (fun d => 1 / (d.totient : ℚ))).sum := by
  have h := sum_card_eq_sum_order_div_totient (G := G) (fun _ => 1)
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h
  rw [h]
  simp only [Multiset.map_map]
  rfl

end FiniteCyclicSubgroups
