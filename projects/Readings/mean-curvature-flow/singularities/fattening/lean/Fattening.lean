/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Order.IsLUB

/-!
# Fattening and discrepancy for two closed tracks

The topological and order arguments are independent of the PDE.
The application supplies the phase identities, approach from earlier good
times, closure of the interiors on good slices and thin boundary slices.
-/

open Set Filter
open scoped ENNReal NNReal Topology

namespace RicciFlow.MeanCurvature


-- BEGIN READER fat_cover
theorem fat_cover {X : Type*} [TopologicalSpace X] {A B : Set X}
    (closed : IsClosed A) (ext : closure Aᶜ ⊆ B) : A ∪ B = univ ∧ frontier A ⊆ A ∩ B := by
  constructor
  · apply eq_univ_of_forall
    intro x
    by_cases h : x ∈ A
    · exact Or.inl h
    · exact Or.inr (ext (subset_closure h))
  · intro x hx
    rw [frontier_eq_closure_inter_closure] at hx
    exact ⟨closed.closure_eq ▸ hx.1, ext hx.2⟩
-- END READER fat_cover

-- BEGIN READER fat_test
theorem fat_test {X : Type*} [TopologicalSpace X] {A B S : Set X}
    (ca : IsClosed A) (cb : IsClosed B) (cover : A ∪ B = univ)
    (conn : IsPreconnected S) (avoid : Disjoint S (A ∩ B)) :
    Disjoint S A ∨ Disjoint S B := by
  have sep : Disjoint Aᶜ Bᶜ := by
    rw [Set.disjoint_iff_inter_eq_empty, ← compl_union, cover, compl_univ]
  have both : S ⊆ Aᶜ ∪ Bᶜ := by
    rw [← compl_inter]
    exact subset_compl_iff_disjoint_right.mpr avoid
  exact (conn.subset_or_subset ca.isOpen_compl cb.isOpen_compl sep both).imp
    subset_compl_iff_disjoint_right.mp subset_compl_iff_disjoint_right.mp
-- END READER fat_test

-- BEGIN READER fat_nested
theorem fat_nested {X : Type*} [TopologicalSpace X] {K : ℕ → Set X}
    {S : Set X} (compact : IsCompact S) (closed : ∀ i, IsClosed (K i))
    (dec : Antitone K) (avoid : Disjoint S (⋂ i, K i)) :
    ∃ i, Disjoint S (K i) := by
  apply compact.elim_directed_family_closed K closed avoid
  exact fun i j => ⟨max i j, dec (le_max_left i j), dec (le_max_right i j)⟩
-- END READER fat_nested

-- BEGIN READER fat_cross
theorem fat_cross {X : Type*} [TopologicalSpace X] {K U : Set X}
    (closed : IsClosed K) (conn : IsPreconnected U)
    (inside : (U ∩ K).Nonempty) (outside : (U ∩ Kᶜ).Nonempty) :
    (U ∩ frontier K).Nonempty := by
  by_contra h
  have sub : U ⊆ interior K ∪ Kᶜ := by
    intro x hx
    by_cases k : x ∈ K
    · exact Or.inl (by
        by_contra a
        exact h ⟨x, hx, (mem_frontier_iff_notMem_interior k).mpr a⟩)
    · exact Or.inr k
  have sep : Disjoint (interior K) Kᶜ :=
    Set.disjoint_left.mpr fun _ a b => b (interior_subset a)
  rcases conn.subset_or_subset isOpen_interior closed.isOpen_compl sep sub with l | r
  · obtain ⟨x, hx, hk⟩ := outside
    exact hk (interior_subset (l hx))
  · obtain ⟨x, hx, hk⟩ := inside
    exact r hx hk
-- END READER fat_cross

-- BEGIN READER fat_approx
theorem fat_approx {X : Type*} [TopologicalSpace X] {K : ℕ → Set X}
    {U : Set X} {p : X} (closed : ∀ i, IsClosed (K i)) (dec : Antitone K)
    (bdry : p ∈ frontier (⋂ i, K i)) (op : IsOpen U) (hp : p ∈ U)
    (conn : IsPreconnected U) :
    ∃ N, ∀ i ≥ N, (U ∩ frontier (K i)).Nonempty := by
  rw [frontier_eq_closure_inter_closure] at bdry
  have pin := (isClosed_iInter closed).closure_eq ▸ bdry.1
  obtain ⟨q, hq, h⟩ := Set.Nonempty.of_closure
    (show (closure (U ∩ (⋂ i, K i)ᶜ)).Nonempty from
      ⟨p, op.inter_closure ⟨hp, bdry.2⟩⟩)
  simp only [mem_compl_iff, mem_iInter, not_forall] at h
  obtain ⟨N, hn⟩ := h
  exact ⟨N, fun i hi => fat_cross (closed i) conn
    ⟨p, hp, mem_iInter.mp pin i⟩ ⟨q, hq, fun e => hn (dec hi e)⟩⟩
-- END READER fat_approx

-- BEGIN READER fat_limit
theorem fat_limit {X : Type*} [TopologicalSpace X] {K : ℕ → Set X}
    {p : X} (closed : ∀ i, IsClosed (K i)) (dec : Antitone K)
    (near : ∀ U : Set X, IsOpen U → p ∈ U → ∀ N, ∃ i ≥ N, (U ∩ frontier (K i)).Nonempty) :
    p ∈ frontier (⋂ i, K i) := by
  have pin : p ∈ ⋂ i, K i := by
    refine mem_iInter.mpr fun N => ?_
    by_contra h
    obtain ⟨i, hi, q, hq, hk⟩ := near _ (closed N).isOpen_compl h N
    exact hq (dec hi ((closed i).frontier_subset hk))
  apply (mem_frontier_iff_notMem_interior pin).mpr
  intro h
  obtain ⟨i, _, q, hq, hk⟩ := near _ isOpen_interior h 0
  exact hk.2 (interior_mono (iInter_subset K i) hq)
-- END READER fat_limit

-- BEGIN READER fat_sides
theorem fat_sides {X : Type*} {K : ℕ → Set X} (dec : Antitone K)
    {U V : Set X} (sides : ∀ i, U ⊆ K i ∨ V ⊆ K i) :
    U ⊆ ⋂ i, K i ∨ V ⊆ ⋂ i, K i := by
  by_cases h : ∀ i, U ⊆ K i
  · exact Or.inl (subset_iInter h)
  obtain ⟨j, hj⟩ := not_forall.mp h
  refine Or.inr (subset_iInter fun i => ?_)
  rcases sides (max i j) with l | r
  · exact False.elim (hj (l.trans (dec (le_max_right i j))))
  · exact r.trans (dec (le_max_left i j))
-- END READER fat_sides

-- BEGIN READER fat_overlap
theorem fat_overlap {X : Type*} [TopologicalSpace X] {A B : Set X} {x : X}
    (openSide : x ∈ interior A) (thick : x ∈ closure (interior B)) :
    (interior (A ∩ B)).Nonempty := by
  rw [interior_inter]
  exact Set.Nonempty.of_closure ⟨x, isOpen_interior.inter_closure ⟨openSide, thick⟩⟩
-- END READER fat_overlap


-- BEGIN READER fat_section
theorem fat_section {X T : Type*} [TopologicalSpace X] [TopologicalSpace T]
    {A : Set (X × T)} {x : X} {t : T}
    (ha : (x, t) ∈ A) (miss : (x, t) ∉ frontier A) :
    x ∈ interior {y | (y, t) ∈ A} := by
  have h : (x, t) ∈ interior A := by
    by_contra hn
    exact miss ((mem_frontier_iff_notMem_interior ha).mpr hn)
  have op : IsOpen {y | (y, t) ∈ interior A} :=
    isOpen_interior.preimage (continuous_id.prodMk continuous_const)
  have sub : {y | (y, t) ∈ interior A} ⊆ {y | (y, t) ∈ A} :=
    fun y hy => (show (y, t) ∈ A from interior_subset (show (y, t) ∈ interior A from hy))
  exact interior_maximal sub op h
-- END READER fat_section

-- BEGIN READER fat_regular
theorem fat_regular {X T : Type*} [TopologicalSpace X] [TopologicalSpace T]
    {A B : Set (X × T)} {x : X} {t : T}
    (ra : {y | (y, t) ∈ A} ⊆ closure (interior {y | (y, t) ∈ A}))
    (rb : {y | (y, t) ∈ B} ⊆ closure (interior {y | (y, t) ∈ B}))
    (h : (x, t) ∈ (A ∩ B) \ (frontier A ∩ frontier B)) :
    (interior {y | (y, t) ∈ A ∩ B}).Nonempty := by
  by_cases m : (x, t) ∈ frontier A
  · have n : (x, t) ∉ frontier B := fun b => h.2 ⟨m, b⟩
    have k := fat_overlap (fat_section h.1.2 n) (ra h.1.1)
    rw [inter_comm] at k
    exact k
  · exact fat_overlap (fat_section h.1.1 m) (rb h.1.2)
-- END READER fat_regular

-- BEGIN READER fat_before
theorem fat_before {X : Type*} [TopologicalSpace X]
    {A B : Set (X × ℝ≥0)} {G : Set ℝ≥0}
    (ra : ∀ s ∈ G, {y | (y, s) ∈ A} ⊆ closure (interior {y | (y, s) ∈ A}))
    (rb : ∀ s ∈ G, {y | (y, s) ∈ B} ⊆ closure (interior {y | (y, s) ∈ B}))
    {x : X} {a t : ℝ≥0}
    (past : (x, t) ∈ closure {p ∈ A ∩ B | p.2 ∈ G ∩ Ioo a t})
    (miss : (x, t) ∉ frontier A ∩ frontier B) :
    ∃ s ∈ G ∩ Ioo a t, (interior {y | (y, s) ∈ A ∩ B}).Nonempty := by
  have op := (isClosed_frontier (s := A)).inter (isClosed_frontier (s := B))
  obtain ⟨⟨y, s⟩, hn, hp, hs⟩ := Set.Nonempty.of_closure
    (show (closure ((frontier A ∩ frontier B)ᶜ ∩
      {p ∈ A ∩ B | p.2 ∈ G ∩ Ioo a t})).Nonempty from
      ⟨(x, t), op.isOpen_compl.inter_closure ⟨miss, past⟩⟩)
  exact ⟨s, hs, fat_regular (ra s hs.1) (rb s hs.1) (x := y) ⟨hp, hn⟩⟩
-- END READER fat_before

-- BEGIN READER fat_thin
theorem fat_thin {X : Type*} [TopologicalSpace X] {M U V : Set X}
    (hu : interior U = ∅) (hv : interior V = ∅) (h : (interior M).Nonempty) :
    M ≠ U ∧ M ≠ V := by
  exact ⟨fun e => h.ne_empty (e ▸ hu), fun e => h.ne_empty (e ▸ hv)⟩
-- END READER fat_thin

-- BEGIN READER fat_difference
theorem fat_difference {X : Type*} {M U V : Set X} (u : U ⊆ M) (v : V ⊆ M) :
    (M ≠ U ∨ M ≠ V) ↔ (M \ (U ∩ V)).Nonempty := by
  constructor
  · intro h
    by_contra hn
    have w : M ⊆ U ∩ V := by
      intro x hx
      by_contra k
      exact hn ⟨x, hx, k⟩
    exact h.elim (fun ne => ne (Subset.antisymm (w.trans inter_subset_left) u))
      (fun ne => ne (Subset.antisymm (w.trans inter_subset_right) v))
  · rintro ⟨x, hx, hn⟩
    by_cases e : M = U
    · exact Or.inr fun k => hn ⟨e ▸ hx, k ▸ hx⟩
    · exact Or.inl e
-- END READER fat_difference

-- BEGIN READER fat_times
theorem fat_times {X : Type*} [TopologicalSpace X]
    {A B : Set (X × ℝ≥0)} {G : Set ℝ≥0}
    (ra : ∀ s ∈ G, {y | (y, s) ∈ A} ⊆ closure (interior {y | (y, s) ∈ A}))
    (rb : ∀ s ∈ G, {y | (y, s) ∈ B} ⊆ closure (interior {y | (y, s) ∈ B}))
    (past : ∀ x t, 0 < t → (x, t) ∈ A ∩ B →
      (x, t) ∈ closure {p ∈ A ∩ B | p.2 ∈ G ∩ Ioo 0 t})
    (thin : ∀ t, 0 < t → interior {y | (y, t) ∈ frontier A} = ∅) :
    sInf {u : ℝ≥0∞ | ∃ t : ℝ≥0, 0 < t ∧ u = t ∧
      (interior {y | (y, t) ∈ A ∩ B}).Nonempty} =
    sInf {u : ℝ≥0∞ | ∃ t : ℝ≥0, 0 < t ∧ u = t ∧
      ∃ x, (x, t) ∈ (A ∩ B) \ (frontier A ∩ frontier B)} := by
  apply le_antisymm
  · refine le_sInf ?_
    rintro _ ⟨t, ht, rfl, x, hx, hn⟩
    obtain ⟨s, hs, h⟩ := fat_before ra rb (past x t ht hx) hn
    exact le_trans (sInf_le (show (s : ℝ≥0∞) ∈ _ from ⟨s, hs.2.1, rfl, h⟩))
      (ENNReal.coe_le_coe.mpr hs.2.2.le)
  · refine sInf_le_sInf ?_
    rintro _ ⟨t, ht, rfl, h⟩
    refine ⟨t, ht, rfl, ?_⟩
    by_contra hn
    have sub : {y | (y, t) ∈ A ∩ B} ⊆ {y | (y, t) ∈ frontier A} := by
      intro x hx
      by_contra m
      exact hn ⟨x, hx, fun p => m p.1⟩
    exact h.ne_empty (eq_empty_of_subset_empty ((interior_mono sub).trans (thin t ht).le))
-- END READER fat_times

-- BEGIN READER fat_endpoint
theorem fat_endpoint {F D : Set ℝ≥0∞}
    (earlier : ∀ t ∈ D, ∃ s ∈ F, s < t) {u : ℝ≥0∞} (hu : u ≤ sInf F) :
    u ∉ D := by
  intro h
  obtain ⟨s, hs, hsu⟩ := earlier u h
  exact hsu.not_ge (hu.trans (sInf_le hs))
-- END READER fat_endpoint

-- BEGIN READER fat_sequence
theorem fat_sequence {F D : Set ℝ≥0∞} (sub : F ⊆ D)
    (earlier : ∀ t ∈ D, ∃ s ∈ F, s < t) (finite : sInf F < ⊤) :
    ∃ u : ℕ → ℝ≥0∞, StrictAnti u ∧ (∀ i, sInf F < u i) ∧
      Tendsto u atTop (𝓝 (sInf F)) ∧ ∀ i, u i ∈ F := by
  have ne : F.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h, sInf_empty] at finite
    exact lt_irrefl _ finite
  exact (isGLB_sInf F).exists_seq_strictAnti_tendsto_of_notMem
    (fun h => fat_endpoint earlier le_rfl (sub h)) ne
-- END READER fat_sequence

end RicciFlow.MeanCurvature
