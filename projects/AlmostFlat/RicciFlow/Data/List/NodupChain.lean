/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Nodup
import Mathlib.Data.Fintype.Card

/-! # Removing cycles from a directed relation chain

Repeated vertices can be removed without reversing any edge. Finite reachable
sets consequently have paths with fewer edges than vertices in the ambient set.
-/

namespace List
variable {α : Type*} {r : α → α → Prop}

/-- An actual relation chain admits a chain with the same endpoints and no
repeated vertex. No symmetry or transitivity of the relation is required. -/
theorem IsChain.exists_nodup_chain {a : α} {l : List α} (h : IsChain r (a :: l)) :
    ∃ t : List α, (a :: t).Nodup ∧ IsChain r (a :: t) ∧
      (a :: t).getLast (cons_ne_nil _ _) = (a :: l).getLast (cons_ne_nil _ _) := by
  classical
  induction l generalizing a with
  | nil => exact ⟨[], by simp, h, rfl⟩
  | cons b l ih =>
    obtain ⟨t, htN, htC, htlast⟩ := ih h.tail
    by_cases ha : a ∈ b :: t
    · obtain ⟨pre, post, heq⟩ := mem_iff_append.mp ha
      rw [heq] at htN htC
      refine ⟨post, (nodup_append.mp htN).2.1, htC.right_of_append, ?_⟩
      have hh : (pre ++ a :: post).getLast (by simp) =
          (b :: l).getLast (cons_ne_nil _ _) := by
        simpa only [heq] using htlast
      rw [getLast_append_of_right_ne_nil _ _ (cons_ne_nil _ _)] at hh
      simpa only [getLast_cons_cons] using hh
    · refine ⟨b :: t, nodup_cons.mpr ⟨ha, htN⟩, .cons_cons h.rel htC, ?_⟩
      simpa only [getLast_cons_cons] using htlast

end List

namespace Relation
variable {α : Type*} {r : α → α → Prop}

/-- Reachability in a finite directed relation has an actual chain with fewer
edges than the number of vertices. The chain is also vertex-injective. -/
theorem ReflTransGen.exists_nodup_chain_length_lt_card [Fintype α] {a b : α}
    (h : ReflTransGen r a b) :
    ∃ l : List α, (a :: l).Nodup ∧ List.IsChain r (a :: l) ∧
      (a :: l).getLast (List.cons_ne_nil _ _) = b ∧ l.length < Fintype.card α := by
  obtain ⟨l, hl, hlast⟩ := List.exists_isChain_cons_of_relationReflTransGen h
  obtain ⟨t, htN, htC, htlast⟩ := hl.exists_nodup_chain
  refine ⟨t, htN, htC, htlast.trans hlast, ?_⟩
  have hh := List.Nodup.length_le_card htN
  simpa only [List.length_cons, Nat.add_one_le_iff] using hh

end Relation
