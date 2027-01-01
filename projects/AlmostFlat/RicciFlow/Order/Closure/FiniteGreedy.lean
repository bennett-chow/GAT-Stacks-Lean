/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Order.Closure
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Tauto
import Lean.Elab.Tactic.Omega

/-! # Greedy generation of a finite set under a closure operator

No exchange law or group structure is required. At each step choose a
minimum-weight element outside the closure of previous choices. The finite
number of uncovered elements decreases strictly, producing an ordered,
nonrepeating generating list with its full prefix minimality property.
-/

open Set

private noncomputable def uncovered {α : Type*} (c : ClosureOperator (Set α))
    (s : Finset α) (B : Set α) : Finset α := by
  classical
  exact s.filter (fun x => x ∉ c B)

private theorem greedy_from_aux {α β : Type*} [LinearOrder β]
    (c : ClosureOperator (Set α)) (s : Finset α) (w : α → β) :
    ∀ n : ℕ, ∀ B : Set α,
      (uncovered c s B).card = n →
      ∃ l : List α, l.Nodup ∧ l.Pairwise (fun x y => w x ≤ w y) ∧
        (∀ x ∈ l, x ∈ s ∧ x ∉ c B) ∧
        (s : Set α) ⊆ c (B ∪ {x | x ∈ l}) ∧
        ∀ pre x post, l = pre ++ x :: post →
          x ∉ c (B ∪ {y | y ∈ pre}) ∧
          ∀ y ∈ s, y ∉ c (B ∪ {z | z ∈ pre}) → w x ≤ w y := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro B hcount
    let T := s.filter (fun x => x ∉ c B)
    by_cases hT : T = ∅
    · refine ⟨[], by simp, by simp, by simp, ?_, ?_⟩
      · intro x hx
        simp only [List.not_mem_nil, ofPred_false, union_empty]
        by_contra hxc
        have hxT : x ∈ T := Finset.mem_filter.mpr ⟨hx, hxc⟩
        rw [hT] at hxT
        exact Finset.notMem_empty x hxT
      · intro pre x post heq
        have hh := congrArg List.length heq
        simp only [List.length_nil, List.length_append, List.length_cons] at hh
        omega
    · obtain ⟨a, ha, hmin⟩ := T.exists_min_image w (Finset.nonempty_iff_ne_empty.mpr hT)
      have haS : a ∈ s := (Finset.mem_filter.mp ha).1
      have haB : a ∉ c B := (Finset.mem_filter.mp ha).2
      let B' := insert a B
      have hBB' : B ⊆ B' := subset_insert _ _
      have haCB' : a ∈ c B' := c.le_closure B' (mem_insert a B)
      have hsub : s.filter (fun x => x ∉ c B') ⊆ T := by
        intro x hx
        obtain ⟨hxs, hxc⟩ := Finset.mem_filter.mp hx
        exact Finset.mem_filter.mpr ⟨hxs, fun h => hxc (c.monotone hBB' h)⟩
      have hproper : s.filter (fun x => x ∉ c B') ⊂ T := by
        apply Finset.ssubset_iff_subset_ne.mpr
        refine ⟨hsub, ?_⟩
        intro heq
        have hh : a ∈ s.filter (fun x => x ∉ c B') := heq ▸ ha
        exact (Finset.mem_filter.mp hh).2 haCB'
      have hlt : (s.filter (fun x => x ∉ c B')).card < n := by
        rw [← hcount]
        exact Finset.card_lt_card hproper
      obtain ⟨l, hnodup, hpairwise, hmem, hspan, hgreedy⟩ := ih _ hlt B' rfl
      have heq (l : List α) : B' ∪ {x | x ∈ l} = B ∪ {x | x ∈ a :: l} := by
        ext x
        simp only [B', mem_union, mem_insert_iff, mem_ofPred_eq, List.mem_cons]
        tauto
      refine ⟨a :: l, ?_, ?_, ?_, ?_, ?_⟩
      · exact List.nodup_cons.mpr ⟨fun h => (hmem a h).2 haCB', hnodup⟩
      · apply List.pairwise_cons.mpr
        refine ⟨?_, hpairwise⟩
        intro x hx
        exact hmin x (Finset.mem_filter.mpr ⟨(hmem x hx).1,
          fun h => (hmem x hx).2 (c.monotone hBB' h)⟩)
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨haS, haB⟩
        · exact ⟨(hmem x hx).1, fun h => (hmem x hx).2 (c.monotone hBB' h)⟩
      · rw [← heq]
        exact hspan
      · intro pre x post hlist
        cases pre with
        | nil =>
          simp only [List.nil_append] at hlist
          obtain ⟨rfl, _⟩ := List.cons.inj hlist
          simp only [List.not_mem_nil, ofPred_false, union_empty]
          exact ⟨haB, fun y hys hy => hmin y (Finset.mem_filter.mpr ⟨hys, hy⟩)⟩
        | cons d pre =>
          simp only [List.cons_append] at hlist
          obtain ⟨rfl, hrest⟩ := List.cons.inj hlist
          rw [← heq pre]
          exact hgreedy pre x post hrest

/-- Every finite set has a nonrepeating greedy generating list for any closure
operator. Each entry is minimum-weight among the elements not yet generated;
the quantification over all list decompositions records every prefix exactly. -/
theorem ClosureOperator.exists_finite_greedy_list {α β : Type*} [LinearOrder β]
    (c : ClosureOperator (Set α)) (s : Finset α) (w : α → β) :
    ∃ l : List α, l.Nodup ∧ l.Pairwise (fun x y => w x ≤ w y) ∧ (∀ x ∈ l, x ∈ s) ∧
      (s : Set α) ⊆ c {x | x ∈ l} ∧
      ∀ pre x post, l = pre ++ x :: post →
        x ∉ c {y | y ∈ pre} ∧ ∀ y ∈ s, y ∉ c {z | z ∈ pre} → w x ≤ w y := by
  classical
  obtain ⟨l, hn, hp, hm, hs, hg⟩ := greedy_from_aux c s w _ ∅ rfl
  refine ⟨l, hn, hp, fun x hx => (hm x hx).1, ?_, ?_⟩
  · simpa only [empty_union] using hs
  · simpa only [empty_union] using hg
