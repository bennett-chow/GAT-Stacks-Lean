/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Order.ConditionallyCompleteLattice.Basic
/-! # A bounded family of compatible truncations has one common supremum -/
set_option autoImplicit false
universe u v
open Set
namespace Function
/-- Pairwise ordered minimum compatibility identifies every value as a truncation
of the same supremum. No nonempty index assumption is needed for this pointwise statement. -/
theorem eq_min_csSup_range_of_compatible {ι : Type u} {α : Type v}
    [LinearOrder ι] [ConditionallyCompleteLinearOrder α] (a b : ι → α)
    (hbdd : BddAbove (range a))
    (hcompat : ∀ i j, i ≤ j → a i = min (b i) (a j)) (i : ι) :
    a i = min (b i) (sSup (range a)) := by
  have hself : a i ≤ b i := (hcompat i i le_rfl).trans_le (min_le_left _ _)
  refine le_antisymm (le_min hself (le_csSup hbdd ⟨i, rfl⟩)) ?_
  apply le_of_not_gt
  intro hlt
  obtain ⟨v, ⟨j, rfl⟩, hj⟩ := exists_lt_of_lt_csSup (s := range a) ⟨a i, i, rfl⟩
    (hlt.trans_le (min_le_right _ _))
  rcases le_total i j with hij | hji
  · have hh : a i < min (b i) (a j) := lt_min (hlt.trans_le (min_le_left _ _)) hj
    exact (ne_of_lt hh) (hcompat i j hij)
  · exact (not_lt_of_ge ((hcompat j i hji).trans_le (min_le_right _ _))) hj
end Function
