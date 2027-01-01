/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
/-! # Finite ordered brackets inside compact real subsets -/
open Set Filter TopologicalSpace
open scoped Topology
/-- Every compact subset of any real time domain has a finite set of ACTUAL
points bracketing each of its points with arbitrarily small width. Empty, disconnected
and singleton compact sets are allowed; no interval assumption is used. -/
theorem IsCompact.exists_finset_order_bracketing
    {I : Set ℝ} {K : Set I} (hK : IsCompact K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ S : Finset I, (∀ t ∈ S, t ∈ K) ∧
      ∀ t ∈ K, ∃ p ∈ S, ∃ q ∈ S, p ≤ t ∧ t ≤ q ∧ (q : ℝ) - p < δ := by
  classical
  have hex (x : K) :
      ∃ p ∈ K ∩ Metric.closedBall (x : I) (δ / 4),
        ∃ q ∈ K ∩ Metric.closedBall (x : I) (δ / 4),
          ∀ t ∈ K ∩ Metric.closedBall (x : I) (δ / 4), p ≤ t ∧ t ≤ q := by
    have hc := hK.inter_right (Metric.isClosed_closedBall (x := (x : I)) (ε := δ / 4))
    have hn : (K ∩ Metric.closedBall (x : I) (δ / 4)).Nonempty :=
      ⟨x,x.2,Metric.mem_closedBall_self (by positivity)⟩
    obtain ⟨p,hp,hmin⟩ := hc.exists_isMinOn hn continuous_subtype_val.continuousOn
    obtain ⟨q,hq,hmax⟩ := hc.exists_isMaxOn hn continuous_subtype_val.continuousOn
    exact ⟨p,hp,q,hq,fun t ht => ⟨hmin ht,hmax ht⟩⟩
  choose p hp q hq hbr using hex
  obtain ⟨centers,hcover⟩ := hK.elim_finite_subcover
    (fun x : K => Metric.ball (x : I) (δ / 4)) (fun _ => Metric.isOpen_ball)
    (by intro t ht; exact mem_iUnion.mpr ⟨⟨t,ht⟩,Metric.mem_ball_self (by positivity)⟩)
  let S : Finset I := centers.image p ∪ centers.image q
  refine ⟨S,?_,?_⟩
  · intro t ht
    rcases Finset.mem_union.mp ht with h | h
    · obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp h
      exact (hp x).1
    · obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp h
      exact (hq x).1
  · intro t ht
    obtain ⟨x,hx,hxt⟩ := mem_iUnion₂.mp (hcover ht)
    have hbt := hbr x t ⟨ht,Metric.ball_subset_closedBall hxt⟩
    refine ⟨p x,Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x,hx,rfl⟩),
      q x,Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x,hx,rfl⟩),hbt.1,hbt.2,?_⟩
    have hpx : |(p x : ℝ) - (x : I)| ≤ δ / 4 := by
      simpa only [Metric.mem_closedBall,Subtype.dist_eq,Real.dist_eq] using (hp x).2
    have hqx : |(q x : ℝ) - (x : I)| ≤ δ / 4 := by
      simpa only [Metric.mem_closedBall,Subtype.dist_eq,Real.dist_eq] using (hq x).2
    have hp' := (abs_le.mp hpx).1
    have hq' := (abs_le.mp hqx).2
    linarith
