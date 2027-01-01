/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Finset.Max

/-! # Executable orders in finite groups

Search only the divisors of the ambient cardinality, using binary powers
for efficient kernel reduction as well as executable evaluation. The pinned noncomputable
`orderOf` occurs in the correctness proof, never in the executable definition.
-/

namespace FiniteGroup

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

omit [Fintype G] [DecidableEq G] in
private theorem binaryPower_eq_pow (g : G) (d : ℕ) : npowBinRec d g = g ^ d := by
  induction d with
  | zero => simp only [npowBinRec_zero, pow_zero]
  | succ d ih => rw [npowBinRec_succ, ih, pow_succ]

private theorem orderCandidates_nonempty (g : G) :
    ((Fintype.card G).divisors.filter (fun d => npowBinRec d g = 1)).Nonempty := by
  refine ⟨Fintype.card G, Finset.mem_filter.mpr
    ⟨?_, by rw [binaryPower_eq_pow]; exact pow_card_eq_one⟩⟩
  exact Nat.mem_divisors.mpr ⟨dvd_rfl, Fintype.card_ne_zero⟩

/-- Compute the element order by testing the finitely many divisors of the group order. -/
def computableOrder (g : G) : ℕ :=
  ((Fintype.card G).divisors.filter (fun d => npowBinRec d g = 1)).min' (orderCandidates_nonempty g)

/-- The executable divisor search returns the mathematical element order. -/
theorem computableOrder_eq_orderOf (g : G) : computableOrder g = orderOf g := by
  apply le_antisymm
  · exact Finset.min'_le _ _ (Finset.mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨orderOf_dvd_card, Fintype.card_ne_zero⟩, by
        rw [binaryPower_eq_pow]; exact pow_orderOf_eq_one g⟩)
  · have hm := Finset.min'_mem _ (orderCandidates_nonempty g)
    obtain ⟨hd, hp⟩ := Finset.mem_filter.mp hm
    rw [binaryPower_eq_pow] at hp
    exact orderOf_le_of_pow_eq_one (Nat.pos_of_mem_divisors hd) hp

end FiniteGroup
