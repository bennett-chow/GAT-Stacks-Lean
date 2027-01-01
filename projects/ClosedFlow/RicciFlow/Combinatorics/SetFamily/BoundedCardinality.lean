/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Counting subsets with bounded cardinality

In the scale-pattern argument of Bamler III, arXiv:2009.03243v2,
`Prop_Quantitative_Strat_preliminary`, a pattern is determined by its
set of bad scales. Allowing at most Q bad scales requires summing over
all possible cardinalities, rather than counting only Q-element subsets.
-/

set_option autoImplicit false

namespace Finset

/-- A nonempty finite set has at most `(Q+1)*card(s)^Q` subsets of
cardinality at most Q. This includes Q=0 and Q larger than card(s). -/
theorem card_filter_powerset_card_le
    {α : Type*} (s : Finset α) (Q : ℕ) (hs : s.Nonempty) :
    (s.powerset.filter (fun t => t.card ≤ Q)).card ≤ (Q + 1) * s.card ^ Q := by
  classical
  have hcover : s.powerset.filter (fun t => t.card ≤ Q) ⊆
      (range (Q + 1)).biUnion (fun j => s.powersetCard j) := by
    intro t ht
    obtain ⟨hts, htQ⟩ := mem_filter.mp ht
    exact mem_biUnion.mpr ⟨t.card, mem_range.mpr (Nat.lt_succ_of_le htQ),
      mem_powersetCard.mpr ⟨mem_powerset.mp hts, rfl⟩⟩
  have hbound := card_biUnion_le_card_mul (range (Q + 1))
    (fun j => s.powersetCard j) (s.card ^ Q) (by
      intro j hj
      rw [card_powersetCard]
      exact (Nat.choose_le_pow s.card j).trans
        (pow_le_pow_right₀ (Nat.succ_le_of_lt hs.card_pos)
          (Nat.le_of_lt_succ (mem_range.mp hj))))
  simpa only [card_range] using (card_le_card hcover).trans hbound

end Finset
