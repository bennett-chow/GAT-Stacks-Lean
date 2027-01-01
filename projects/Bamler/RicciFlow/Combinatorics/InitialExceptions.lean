/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range

/-! # Adding a bounded initial segment to exceptional indices -/

set_option autoImplicit false

namespace Finset

/-- Marking every index below L as exceptional adds at most L to any
existing finite exceptional-index count, uniformly in the horizon m. -/
theorem card_filter_initial_or_le
    (P : ℕ → Prop) [DecidablePred P] (m L q : ℕ)
    (hq : ((range m).filter P).card ≤ q) :
    ((range m).filter (fun j => j < L ∨ P j)).card ≤ L + q := by
  have hsub : (range m).filter (fun j => j < L ∨ P j) ⊆
      range L ∪ (range m).filter P := by
    intro j hj
    obtain ⟨hjm, hjL | hjP⟩ := mem_filter.mp hj
    · exact mem_union.mpr (Or.inl (mem_range.mpr hjL))
    · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hjm, hjP⟩))
  exact (card_le_card hsub).trans
    ((card_union_le _ _).trans (by simpa only [card_range] using Nat.add_le_add_left hq L))

end Finset
