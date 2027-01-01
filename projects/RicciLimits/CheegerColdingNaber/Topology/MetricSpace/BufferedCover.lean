/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Data.Finset.Card

/-!
# Pruning a finite cover inside a buffered domain

Keep exactly those inner sets meeting the target. A radius bound and a closed
neighborhood contained in the ambient domain then keep the full enlarged sets
inside the domain. The subfamily relation preserves every overlap bound.
-/

open Set Metric
namespace Metric

open Classical in
/-- A finite cover can be pruned so every full enlarged set lies in the buffer. -/
theorem exists_finset_subcover_of_cthickening_subset
    {X ι : Type*} [PseudoMetricSpace X] (s : Finset ι) (A V : ι → Set X) (c : ι → X)
    {K U : Set X} {a b δ : ℝ}
    (hcover : K ⊆ ⋃ i ∈ s, A i)
    (hA : ∀ i ∈ s, A i ⊆ closedBall (c i) a)
    (hV : ∀ i ∈ s, V i ⊆ closedBall (c i) b)
    (hδ : a + b ≤ δ) (hbuffer : cthickening δ K ⊆ U) :
    ∃ t : Finset ι, t ⊆ s ∧ K ⊆ ⋃ i ∈ t, A i ∧ ∀ i ∈ t, V i ⊆ U := by
  classical
  refine ⟨s.filter (fun i => (A i ∩ K).Nonempty), Finset.filter_subset _ _, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (hcover hx)
    exact mem_iUnion₂.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, x, hxi, hx⟩, hxi⟩
  · intro i hi p hp
    obtain ⟨hi, x, hxA, hxK⟩ := Finset.mem_filter.mp hi
    apply hbuffer
    apply mem_cthickening_of_dist_le p x δ K hxK
    have hx := hA i hi hxA
    have hp := hV i hi hp
    calc
      dist p x ≤ dist p (c i) + dist (c i) x := dist_triangle _ _ _
      _ ≤ b + a := add_le_add hp (by rw [dist_comm]; exact hx)
      _ ≤ δ := by linarith
end Metric
