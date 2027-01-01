/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic.Linarith

/-!
# Extending an open end across a frontier

A region can be enlarged by a second neck whose middle sphere goes
through the frontier. We separate the set and metric arguments from
the geometric construction of the common transverse graph.
-/

open Metric Set Topology

namespace RicciFlow.Topology.NeckContinuation

section Sides
variable {X : Type*} [TopologicalSpace X] {A B T U V : Set X}

-- BEGIN READER separate
theorem separate (connected : IsPreconnected B) (oa : IsOpen A)
    (miss : Disjoint B (frontier A)) : B ⊆ A ∨ B ⊆ (closure A)ᶜ := by
  have cov : B ⊆ A ∪ (closure A)ᶜ := by
    intro x hx
    by_cases h : x ∈ closure A
    · left
      by_contra out
      exact disjoint_left.mp miss hx ⟨h, fun e => out (interior_subset e)⟩
    · exact Or.inr h
  exact connected.subset_or_subset oa isClosed_closure.isOpen_compl
    (disjoint_left.mpr fun _ ha hc => hc (subset_closure ha)) cov
-- END READER separate

-- BEGIN READER halves
theorem halves (oa : IsOpen A) (edge : frontier A = T)
    (cu : IsPreconnected U) (cv : IsPreconnected V)
    (du : Disjoint U T) (dv : Disjoint V T)
    (inward : (U ∩ A).Nonempty) (outward : (V \ A).Nonempty) :
    U ⊆ A ∧ V ⊆ (closure A)ᶜ := by
  subst T
  obtain ⟨x, hx, ha⟩ := inward
  obtain ⟨y, hy, hn⟩ := outward
  exact ⟨(separate cu oa du).resolve_right (fun h => h hx (subset_closure ha)),
    (separate cv oa dv).resolve_left (fun h => hn (h hy))⟩
-- END READER halves

-- BEGIN READER attach
theorem attach {L N : Set X} (sub : L ⊆ A) (tail : A \ L ⊆ N)
    (ol : IsOpen L) (edge : frontier L = T) (on' : IsOpen N)
    (chart : N = U ∪ T ∪ V) (cu : IsPreconnected U) (cv : IsPreconnected V)
    (du : Disjoint U T) (dv : Disjoint V T)
    (inward : (U ∩ L).Nonempty) (outward : (V \ L).Nonempty) :
    IsOpen (L ∪ N) ∧ A ∪ N = L ∪ N ∧ L ∪ N = closure L ∪ V ∧ Disjoint (closure L) V := by
  obtain ⟨back, front⟩ := halves ol edge cu cv du dv inward outward
  refine ⟨ol.union on', ?_, ?_, disjoint_left.mpr (fun _ hl hv => front hv hl)⟩
  · apply Subset.antisymm _ (union_subset_union_left N sub)
    refine union_subset ?_ subset_union_right
    intro x hx
    by_cases h : x ∈ L
    · exact Or.inl h
    · exact Or.inr (tail ⟨hx, h⟩)
  · rw [chart, closure_eq_self_union_frontier, edge, ← union_assoc, ← union_assoc,
      union_eq_self_of_subset_right back]
-- END READER attach

end Sides

section Exhaustion
variable {X : Type*} [PseudoMetricSpace X] {A : ℕ → Set X}

-- BEGIN READER exhaust
theorem exhaust [LocallyConnectedSpace X] [PreconnectedSpace X]
    (openA : ∀ n, IsOpen (A n)) (ne : (A 0).Nonempty)
    {r : ℝ} (hr : 0 < r)
    (wide : ∀ n, ∀ z ∈ frontier (A n), ball z r ⊆ A (n + 1)) :
    ⋃ n, A n = univ := by
  have closed : IsClosed (⋃ n, A n) := by
    apply isClosed_of_closure_subset
    intro x hx
    obtain ⟨B, b, c, small⟩ := locallyConnectedSpace_iff_connected_subsets.mp
      (inferInstance : LocallyConnectedSpace X) x _ (ball_mem_nhds x hr)
    obtain ⟨y, hy, h⟩ := mem_closure_iff_nhds.mp hx B b
    obtain ⟨n, hn⟩ := mem_iUnion.mp h
    by_cases d : Disjoint B (frontier (A n))
    · have incl := (separate c (openA n) d).resolve_right (fun e => e hy (subset_closure hn))
      exact mem_iUnion.mpr ⟨n, incl (mem_of_mem_nhds b)⟩
    · obtain ⟨z, hz, edge⟩ := not_disjoint_iff_nonempty_inter.mp d
      have near : x ∈ ball z r := by
        rw [mem_ball, dist_comm]
        exact small hz
      exact mem_iUnion.mpr ⟨n + 1, wide n z edge near⟩
  exact IsClopen.eq_univ ⟨closed, isOpen_iUnion openA⟩ (ne.mono (subset_iUnion A 0))
-- END READER exhaust

-- BEGIN READER compact
theorem compact [LocallyConnectedSpace X] [PreconnectedSpace X] [CompactSpace X]
    (openA : ∀ n, IsOpen (A n)) (ne : (A 0).Nonempty) (inc : ∀ n, A n ⊆ A (n + 1))
    {r : ℝ} (hr : 0 < r)
    (wide : ∀ n, ∀ z ∈ frontier (A n), ball z r ⊆ A (n + 1)) :
    ∃ n, A n = univ := by
  have full := exhaust openA ne hr wide
  have mono : Monotone A := monotone_nat_of_le_succ inc
  obtain ⟨n, hn⟩ := isCompact_univ.elim_directed_cover A openA full.ge mono.directed_le
  exact ⟨n, eq_univ_of_univ_subset hn⟩
-- END READER compact

variable {ι : Type*} (E : ι → Set X)

-- BEGIN READER stop
theorem stop [LocallyConnectedSpace X] [PreconnectedSpace X] [CompactSpace X]
    (start : ι) (ne : (E start).Nonempty)
    (opened : ∀ i, IsOpen (E i)) (rim : ∀ i, (frontier (E i)).Nonempty)
    {r : ℝ} (hr : 0 < r) :
    ∃ i, ¬ ∃ j, E i ⊆ E j ∧ ∀ z ∈ frontier (E i), ball z r ⊆ E j := by
  by_contra h
  have step : ∀ i, ∃ j, E i ⊆ E j ∧ ∀ z ∈ frontier (E i), ball z r ⊆ E j := by
    intro i
    by_contra blocked
    exact h ⟨i, blocked⟩
  choose next gain using step
  let seq : ℕ → ι := Nat.rec start (fun _ i => next i)
  obtain ⟨n, full⟩ := compact (A := fun n => E (seq n)) (fun n => opened _) ne
    (fun n => (gain (seq n)).1) hr (fun n => (gain (seq n)).2)
  have edge := rim (seq n)
  change E (seq n) = univ at full
  rw [full, frontier_univ] at edge
  exact not_nonempty_empty edge
-- END READER stop

-- BEGIN READER last
theorem last [LocallyConnectedSpace X] [PreconnectedSpace X] [CompactSpace X]
    (start : ι) (ne : (E start).Nonempty)
    (opened : ∀ i, IsOpen (E i)) (rim : ∀ i, (frontier (E i)).Nonempty)
    {r : ℝ} (hr : 0 < r) (neck : X → Prop)
    (extend : ∀ i, ∀ x ∈ frontier (E i), neck x →
      ∃ j, E i ⊆ E j ∧ ∀ z ∈ frontier (E i), ball z r ⊆ E j) :
    ∃ i, (frontier (E i)).Nonempty ∧ ∀ x ∈ frontier (E i), ¬ neck x := by
  obtain ⟨i, blocked⟩ := stop E start ne opened rim hr
  exact ⟨i, rim i, fun x hx h => blocked (extend i x hx h)⟩
-- END READER last

-- BEGIN READER core
theorem core [LocallyConnectedSpace X] [PreconnectedSpace X] [CompactSpace X]
    (start : ι) (ne : (E start).Nonempty)
    (opened : ∀ i, IsOpen (E i)) (rim : ∀ i, (frontier (E i)).Nonempty)
    {r : ℝ} (hr : 0 < r) (neck : X → Prop)
    (extend : ∀ i, ∀ x ∈ frontier (E i), neck x →
      ∃ j, E i ⊆ E j ∧ ∀ z ∈ frontier (E i), ball z r ⊆ E j)
    {κ : Type*} (K : κ → Set X) (cover : ∀ x, neck x ∨ ∃ k, x ∈ K k) :
    ∃ i k, (K k ∩ frontier (E i)).Nonempty := by
  obtain ⟨i, ⟨x, hx⟩, out⟩ := last E start ne opened rim hr neck extend
  obtain ⟨k, h⟩ := (cover x).resolve_left (out x hx)
  exact ⟨i, k, x, h, hx⟩
-- END READER core

end Exhaustion

section Distances

variable {X : Type*} [PseudoMetricSpace X] {A S N : Set X}
variable {p : X} {H h g b : ℝ}

-- BEGIN READER depth
theorem depth {a : ℝ} (len : 0 < H) (scale : 0 < h) (ratio : h / 2 ≤ g)
    (cost : 99 / 100 * g * |a| ≤ 267 / 1000 * H * h) : |a| < 54 / 100 * H := by
  by_contra! bad
  have est := mul_le_mul ratio bad (by positivity) (by linarith)
  linarith [mul_pos len scale]
-- END READER depth

-- BEGIN READER rim
theorem rim (endpoints : frontier A ⊆ closure S)
    (strip : ∀ y ∈ S, dist y p ≤ 267 / 1000 * H * h) :
    ∀ z ∈ frontier A, dist z p ≤ 267 / 1000 * H * h := by
  have bound : S ⊆ closedBall p (267 / 1000 * H * h) := fun y hy => strip y hy
  exact fun _ hz => closure_minimal bound isClosed_closedBall (endpoints hz)
-- END READER rim

-- BEGIN READER room
theorem room (len : 0 < H) (pos : 0 < b) (scale : b ≤ h) (ratio : h / 2 ≤ g)
    (endpoints : frontier A ⊆ closure S)
    (strip : ∀ y ∈ S, dist y p ≤ 267 / 1000 * H * h)
    (exit : ball p (99 / 100 * H * g) ⊆ N) :
    ∀ z ∈ frontier A, ball z (H * b / 5) ⊆ N := by
  intro z hz w hw
  apply exit
  rw [mem_ball] at hw ⊢
  have near := rim endpoints strip z hz
  have step := mul_le_mul_of_nonneg_left scale len.le
  have gain := mul_le_mul_of_nonneg_left ratio len.le
  linarith [dist_triangle w z p, mul_pos len pos]
-- END READER room

end Distances

section Continuation
variable {X : Type*} [PseudoMetricSpace X] {A B : Set X} {H b : ℝ} {p : X}

/-- Data at a cut, before proving that the new region contains the old
one or that the old frontier has uniform room inside the new region. -/
structure Cut (A B : Set X) (p : X) (H b : ℝ) where
  L : Set X
  N : Set X
  T : Set X
  U : Set X
  V : Set X
  h : ℝ
  g : ℝ
  openL : IsOpen L
  edge : frontier L = T
  neck : IsOpen N
  split : N = U ∪ T ∪ V
  back : IsPreconnected U
  front : IsPreconnected V
  du : Disjoint U T
  dv : Disjoint V T
  inside : (U ∩ L).Nonempty
  outside : (V \ L).Nonempty
  result : B = closure L ∪ V
  scale : b ≤ h
  ratio : h / 2 ≤ g
  strip : ∀ y ∈ A \ L, dist y p ≤ 267 / 1000 * H * h
  exit : ball p (99 / 100 * H * g) ⊆ N
  retained : closure L ⊆ A
  openA : IsOpen A

-- BEGIN READER far
theorem far (c : Cut A B p H b) : frontier A ⊆ closure (A \ c.L) := by
  intro z hz
  have miss : z ∉ closure c.L := by
    intro h
    rw [c.openA.frontier_eq] at hz
    exact hz.2 (c.retained h)
  apply mem_closure_iff_nhds.mpr
  intro W hw
  have h := Filter.inter_mem hw (isClosed_closure.isOpen_compl.mem_nhds miss)
  obtain ⟨x, ⟨hx, away⟩, ha⟩ :=
    mem_closure_iff_nhds.mp (frontier_subset_closure hz) _ h
  exact ⟨x, hx, ha, fun hl => away (subset_closure hl)⟩
-- END READER far

-- BEGIN READER advance
theorem advance (c : Cut A B p H b) (len : 0 < H) (pos : 0 < b) :
    A ∪ c.N = B ∧ Disjoint (closure c.L) c.V ∧
    ∀ z ∈ frontier A, ball z (H * b / 5) ⊆ B := by
  have wide := room len pos c.scale c.ratio (far c) c.strip c.exit
  have tail : A \ c.L ⊆ c.N := by
    intro y hy
    apply c.exit
    rw [mem_ball]
    have gain := mul_le_mul_of_nonneg_left c.ratio len.le
    have big := mul_le_mul_of_nonneg_left c.scale len.le
    linarith [c.strip y hy, mul_pos len pos]
  obtain ⟨_, glued, ends, dis⟩ :=
    attach (subset_closure.trans c.retained) tail c.openL c.edge c.neck c.split c.back c.front
      c.du c.dv c.inside c.outside
  have eq := glued.trans (ends.trans c.result.symm)
  exact ⟨eq, dis, fun z hz => (wide z hz).trans (subset_union_right.trans eq.le)⟩
-- END READER advance

-- BEGIN READER terminal
theorem terminal [LocallyConnectedSpace X] [PreconnectedSpace X] [CompactSpace X]
    {ι : Type*} (E : ι → Set X) (start : ι) (ne : (E start).Nonempty)
    (opened : ∀ i, IsOpen (E i)) (edge : ∀ i, (frontier (E i)).Nonempty)
    (len : 0 < H) (pos : 0 < b) (neck : X → Prop)
    (next : ∀ i, ∀ x ∈ frontier (E i), neck x →
      ∃ j, Nonempty (Cut (E i) (E j) x H b))
    {κ : Type*} (K : κ → Set X) (cover : ∀ x, neck x ∨ ∃ k, x ∈ K k) :
    ∃ i k, (K k ∩ frontier (E i)).Nonempty := by
  apply core E start ne opened edge (show 0 < H * b / 5 by positivity) neck _ K cover
  intro i x hx center
  obtain ⟨j, ⟨c⟩⟩ := next i x hx center
  obtain ⟨eq, _, wide⟩ := advance c len pos
  exact ⟨j, fun y hy => eq ▸ (show y ∈ E i ∪ c.N from Or.inl hy), wide⟩
-- END READER terminal

end Continuation

end RicciFlow.Topology.NeckContinuation
