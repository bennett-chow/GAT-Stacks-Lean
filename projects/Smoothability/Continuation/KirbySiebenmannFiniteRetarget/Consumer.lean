import Continuation.KirbySiebenmannFiniteRetarget.All

/-! A common open neighborhood of two prescribed points of an actual chart overlap. -/
noncomputable section
open Set Topology TopologicalSpace Smoothability IndexTheory.Donaldson

example {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Model4 M]
    (c d : TopologicalMicrobundleChart Model4 (topologicalDiagonalSection (M := M))
      (topologicalDiagonalProjection (M := M))) (x y : M)
    (hxc : x ∈ c.baseSet) (hyc : y ∈ c.baseSet) (hxd : x ∈ d.baseSet) (hyd : y ∈ d.baseSet) :
    ∃ N : Opens (M × M), ∃ H : c.totalSet ≃ₜ N, (∀ z, (H z).val.1 = z.val.1) ∧
      ∃ V : Opens M, x ∈ V ∧ y ∈ V ∧
        ∀ p ∈ V, ∀ v : M, (p, v) ∈ N ↔ (p, v) ∈ d.chart.source := by
  have hfill : c.FillsOverBase c.totalSet :=
    (inter_eq_left.mpr fun z hz => c.projection_mem_base_of_source hz).symm
  have hN : IsDiagonalBundleNeighborhoodOn c.totalSet c.baseSet :=
    ⟨fun _ hz => c.projection_mem_base_of_source hz, fun p hp => ⟨c, hp, le_rfl, hfill⟩⟩
  let K : Set M := {x, y}
  have hK : IsCompact K := (isCompact_singleton (x := y)).insert x
  have hKc : K ⊆ c.baseSet := insert_subset hxc (singleton_subset_iff.mpr hyc)
  have hKd : K ⊆ d.baseSet := insert_subset hxd (singleton_subset_iff.mpr hyd)
  obtain ⟨T, _, H, hp, _, V, hv, he⟩ :=
    exists_retarget_diagonal_compact_overlap c.totalSet c.baseSet hN d K hK hKc hKd
  exact ⟨T, H, hp, V, hv (mem_insert x _), hv (mem_insert_of_mem _ (mem_singleton y)), he⟩
