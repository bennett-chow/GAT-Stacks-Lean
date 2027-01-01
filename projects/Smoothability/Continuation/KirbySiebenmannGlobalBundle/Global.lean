import Continuation.KirbySiebenmannGlobalBundle.Enlarge

/-! A genuine whole-fiber bundle neighborhood of the entire original diagonal. -/
noncomputable section
open Set Topology TopologicalSpace
namespace Smoothability
open IndexTheory.Donaldson

private theorem cover_finitely_many_cores {M ι : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Model4 M] (c : ι → TopologicalMicrobundleChart Model4
      (topologicalDiagonalSection (M := M)) (topologicalDiagonalProjection (M := M)))
    (K : ι → Set M) (hK : ∀ i, IsCompact (K i)) (hc : ∀ i, K i ⊆ (c i).baseSet)
    (t : Finset ι) : ∃ B : Opens M, (⋃ i ∈ t, K i) ⊆ B ∧
      ∃ N : Opens (M × M), IsDiagonalBundleNeighborhoodOn N B := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨⊥, by simp, ⊥, IsDiagonalBundleNeighborhoodOn.empty⟩
  | @insert i t _ ih =>
    obtain ⟨B, hJB, N, hN⟩ := ih
    obtain ⟨B', hcov, N', hN'⟩ := exists_enlarge_diagonal_bundle_neighborhood N B hN
      (⋃ j ∈ t, K j) (t.isCompact_biUnion fun j _ => hK j) hJB (c i) (K i) (hK i) (hc i)
    refine ⟨B', ?_, N', hN'⟩
    intro y hy
    obtain ⟨j, hj⟩ := mem_iUnion.mp hy
    obtain ⟨hjt, hyj⟩ := mem_iUnion.mp hj
    rcases Finset.mem_insert.mp hjt with rfl | h
    · exact hcov (Or.inr hyj)
    · exact hcov (Or.inl (mem_iUnion_of_mem j (mem_iUnion_of_mem h hyj)))

/-- The given compact Hausdorff topological four-manifold has a single open neighborhood
of its actual diagonal in M × M whose first projection has a full Model4 product chart
around every base point. Each source is the complete restriction of this same neighborhood
over the original open chart base; the zero section is the literal diagonal. -/
theorem exists_diagonal_full_fiber_bundle_neighborhood {M : Type*} [TopologicalSpace M]
    [T2Space M] [CompactSpace M] [ChartedSpace Model4 M] :
    ∃ N : Opens (M × M), (∀ y : M, (y, y) ∈ N) ∧ ∀ y : M,
      ∃ c : TopologicalMicrobundleChart Model4 (topologicalDiagonalSection (M := M))
        (topologicalDiagonalProjection (M := M)), y ∈ c.baseSet ∧
          c.chart.source = (N : Set (M × M)) ∩ Prod.fst ⁻¹' (c.baseSet : Set M) := by
  classical
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Model4 M
  choose c hc using fun x : M => exists_topologicalDiagonalMicrobundleChart (chartAt Model4 x) x
    (mem_chart_source Model4 x)
  have hsmall (x : M) : ∃ C : Set M, IsCompact C ∧ x ∈ interior C ∧ C ⊆ (c x).baseSet := by
    obtain ⟨C, hC, _, hmem, hsub⟩ := exists_compact_closed_between
      (isCompact_singleton (x := x)) (c x).baseSet.isOpen (singleton_subset_iff.mpr (hc x))
    exact ⟨C, hC, hmem (mem_singleton x), hsub⟩
  choose C hC hmem hsub using hsmall
  obtain ⟨t, ht⟩ := (isCompact_univ : IsCompact (univ : Set M)).elim_finite_subcover
    (fun x : M => interior (C x)) (fun _ => isOpen_interior)
    (fun y _ => mem_iUnion_of_mem y (hmem y))
  obtain ⟨B, hB, N, hN⟩ := cover_finitely_many_cores c C hC hsub t
  have hbase (y : M) : y ∈ B := by
    obtain ⟨i, hi⟩ := mem_iUnion.mp (ht (mem_univ y))
    obtain ⟨hit, hy⟩ := mem_iUnion.mp hi
    exact hB (mem_iUnion_of_mem i (mem_iUnion_of_mem hit (interior_subset hy)))
  have hcharts (y : M) := hN.2 y (hbase y)
  refine ⟨N, ?_, ?_⟩
  · intro y
    obtain ⟨d, hd, _, hf⟩ := hcharts y
    have he : d.chart.source = (N : Set (M × M)) ∩ Prod.fst ⁻¹' (d.baseSet : Set M) := hf
    have hdiag : (y, y) ∈ (N : Set (M × M)) ∩ Prod.fst ⁻¹' (d.baseSet : Set M) :=
      he ▸ d.section_mem_source y hd
    exact hdiag.1
  · intro y
    obtain ⟨d, hd, _, hf⟩ := hcharts y
    exact ⟨d, hd, hf⟩

end Smoothability
