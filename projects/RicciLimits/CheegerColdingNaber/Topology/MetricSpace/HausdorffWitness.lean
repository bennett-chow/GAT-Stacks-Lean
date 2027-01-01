/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Topology.MetricSpace.HausdorffSelection
import Mathlib.Topology.Sequences

/-! Witnesses in Hausdorff-converging nonempty compact sets admit convergent
subsequences landing in the prescribed compact limit. No proper ambient space
is required; nearest points in the compact limit provide the compactness. -/

noncomputable section
open Set Metric Filter TopologicalSpace
open scoped Topology
namespace TopologicalSpace.NonemptyCompacts

/-- Any selected points in Hausdorff-converging compact sets have
a subsequence converging to a point of the compact limit. -/
theorem exists_subseq_tendsto_of_mem
    {X : Type*} [MetricSpace X] {K : ℕ → NonemptyCompacts X} {L : NonemptyCompacts X}
    (hK : Tendsto K atTop (𝓝 L)) (z : ℕ → X) (hz : ∀ n, z n ∈ K n) :
    ∃ y ∈ L, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (z ∘ φ) atTop (𝓝 y) := by
  choose w hw hd using fun n => L.isCompact.exists_infDist_eq_dist L.nonempty (z n)
  have hclose : Tendsto (fun n => dist (w n) (z n)) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => dist_nonneg) _ (tendsto_iff_dist_tendsto_zero.mp hK)
    intro n
    rw [dist_comm, ← hd n]
    exact infDist_le_hausdorffDist_of_mem (hz n)
      (hausdorffEDist_ne_top_of_nonempty_of_bounded (K n).nonempty L.nonempty
        (K n).isCompact.isBounded L.isCompact.isBounded)
  obtain ⟨y, hy, φ, hφ, ht⟩ := L.isCompact.tendsto_subseq hw
  exact ⟨y, hy, φ, hφ, ht.congr_dist (hclose.comp hφ.tendsto_atTop)⟩
end TopologicalSpace.NonemptyCompacts
