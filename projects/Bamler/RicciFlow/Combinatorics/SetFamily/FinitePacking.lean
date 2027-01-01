/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Data.Finset.Pairwise
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Find

/-! # Finite covering families from a packing bound

A bound on every finite disjoint subfamily gives a finite maximal family.
Its indices stay in the original set; no compactness or topology is needed.
-/

set_option autoImplicit false

namespace Set

/-- A finite packing bound produces a disjoint subfamily meeting every
original set, with all selected indices in the original index set.
The index set itself may be infinite or empty. -/
theorem exists_finset_pairwiseDisjoint_intersects_of_card_le
    {ι α : Type*} (S : Set ι) (B : ι → Set α) (N : ℕ)
    (hne : ∀ i ∈ S, (B i).Nonempty)
    (hbound : ∀ u : Finset ι, (u : Set ι) ⊆ S →
      (u : Set ι).PairwiseDisjoint B → u.card ≤ N) :
    ∃ u : Finset ι, (u : Set ι) ⊆ S ∧ (u : Set ι).PairwiseDisjoint B ∧
      u.card ≤ N ∧ ∀ i ∈ S, ∃ j ∈ u, (B i ∩ B j).Nonempty := by
  classical
  let P := fun n => ∃ u : Finset ι,
    (u : Set ι) ⊆ S ∧ (u : Set ι).PairwiseDisjoint B ∧ u.card = n
  have hzero : P 0 := ⟨∅, by simp, by simp, rfl⟩
  obtain ⟨u, huS, huB, hcard⟩ := Nat.findGreatest_spec (Nat.zero_le N) hzero
  refine ⟨u, huS, huB, hbound u huS huB, ?_⟩
  intro i hi
  by_contra hmiss
  have hdis (j : ι) (hj : j ∈ u) : Disjoint (B i) (B j) := by
    by_contra h
    exact hmiss ⟨j, hj, not_disjoint_iff_nonempty_inter.mp h⟩
  have hiu : i ∉ u := by
    intro hmem
    have hb := hdis i hmem
    obtain ⟨x, hx⟩ := hne i hi
    exact (disjoint_left.mp hb) hx hx
  have hinsertS : (↑(insert i u) : Set ι) ⊆ S := by
    simpa only [Finset.coe_insert] using insert_subset hi huS
  have hinsertB : (↑(insert i u) : Set ι).PairwiseDisjoint B := by
    simpa only [Finset.coe_insert] using huB.insert (fun j hj _ => hdis j hj)
  have hP : P (insert i u).card := ⟨insert i u, hinsertS, hinsertB, rfl⟩
  have hmax := Nat.le_findGreatest (hbound (insert i u) hinsertS hinsertB) hP
  rw [Finset.card_insert_of_notMem hiu, hcard] at hmax
  exact Nat.not_succ_le_self _ hmax

/-- If intersecting small neighborhoods place their centers in enlarged
neighborhoods, the same packing bound gives a cover centered in the
original set. In particular, passing to a larger ambient set never changes
the required location of the selected centers. -/
theorem exists_finset_cover_of_pairwiseDisjoint_card_le
    {α : Type*} (S : Set α) (B C : α → Set α) (N : ℕ)
    (hne : ∀ x ∈ S, (B x).Nonempty)
    (hbound : ∀ u : Finset α, (u : Set α) ⊆ S →
      (u : Set α).PairwiseDisjoint B → u.card ≤ N)
    (henlarge : ∀ x ∈ S, ∀ y ∈ S, (B x ∩ B y).Nonempty → x ∈ C y) :
    ∃ u : Finset α, (u : Set α) ⊆ S ∧ (u : Set α).PairwiseDisjoint B ∧
      u.card ≤ N ∧ S ⊆ ⋃ y ∈ u, C y := by
  obtain ⟨u, huS, huB, hcard, hmeet⟩ :=
    exists_finset_pairwiseDisjoint_intersects_of_card_le S B N hne hbound
  refine ⟨u, huS, huB, hcard, ?_⟩
  intro x hx
  obtain ⟨y, hy, hxy⟩ := hmeet x hx
  exact mem_iUnion.mpr ⟨y, mem_iUnion.mpr ⟨hy, henlarge x hx y (huS hy) hxy⟩⟩

end Set
