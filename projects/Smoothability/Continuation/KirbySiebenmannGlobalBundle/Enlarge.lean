import Continuation.KirbySiebenmannGlobalBundle.Atlas

/-! Enlarge an original diagonal bundle neighborhood to cover one additional compact chart core. -/
noncomputable section
open Set Topology TopologicalSpace
namespace Smoothability
open IndexTheory.Donaldson

/-- Cover an earlier compact base core and a new compact core in a given chart by the same
full-fiber product neighborhood. The two actual open sets are glued only after their old
and target chart fibers agree over the full intersection of the base closures. -/
theorem exists_enlarge_diagonal_bundle_neighborhood {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Model4 M] (N : Opens (M × M)) (B : Opens M)
    (hN : IsDiagonalBundleNeighborhoodOn N B) (J : Set M) (hJ : IsCompact J) (hJB : J ⊆ B)
    (d : TopologicalMicrobundleChart Model4 (topologicalDiagonalSection (M := M))
      (topologicalDiagonalProjection (M := M))) (K : Set M) (hK : IsCompact K)
    (hKd : K ⊆ d.baseSet) :
    ∃ B' : Opens M, J ∪ K ⊆ B' ∧
      ∃ N' : Opens (M × M), IsDiagonalBundleNeighborhoodOn N' B' := by
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Model4 M
  obtain ⟨L₀, hLc, _, hJ₀, hLB⟩ := exists_compact_closed_between hJ B.isOpen hJB
  obtain ⟨L₁, _, hLcl, hK₁, hLd⟩ := exists_compact_closed_between hK d.baseSet.isOpen hKd
  let B₀ : Opens M := ⟨interior L₀, isOpen_interior⟩
  let B₁ : Opens M := ⟨interior L₁, isOpen_interior⟩
  obtain ⟨T, hT, _, _, _, V, hV, hmatch⟩ := exists_retarget_diagonal_compact_overlap
    N B hN d (L₀ ∩ L₁) (hLc.inter_right hLcl) (fun _ hx => hLB hx.1) (fun _ hx => hLd hx.2)
  let E₀ := restrictDiagonalNeighborhood T B₀
  let E₁ := restrictDiagonalNeighborhood d.totalSet B₁
  have hf₀ : IsDiagonalBundleNeighborhoodOn E₀ B₀ := hT.restrict B₀ (interior_subset.trans hLB)
  have hf₁ : IsDiagonalBundleNeighborhoodOn E₁ B₁ :=
    d.isDiagonalBundleNeighborhoodOn.restrict B₁ (interior_subset.trans hLd)
  refine ⟨B₀ ⊔ B₁, union_subset_union hJ₀ hK₁, E₀ ⊔ E₁, hf₀.union hf₁ ?_⟩
  intro y hy₀ hy₁ x
  have hv := hV (show y ∈ L₀ ∩ L₁ from ⟨interior_subset hy₀, interior_subset hy₁⟩)
  change ((y, x) ∈ T ∧ y ∈ B₀) ↔ ((y, x) ∈ d.chart.source ∧ y ∈ B₁)
  exact (and_iff_left hy₀).trans ((hmatch y hv x).trans (and_iff_left hy₁).symm)

end Smoothability
