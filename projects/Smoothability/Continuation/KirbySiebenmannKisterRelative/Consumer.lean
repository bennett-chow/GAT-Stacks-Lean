import Continuation.KirbySiebenmannKisterRelative.All

/-! Actual source membership near a new point and a protected compact set. -/
noncomputable section
open Set Topology TopologicalSpace Smoothability IndexTheory.Donaldson

private theorem mem_source_iff_range {M : Type*} [TopologicalSpace M]
    (c : TopologicalMicrobundleChart Model4 (topologicalDiagonalSection (M := M))
      (topologicalDiagonalProjection (M := M))) {p : M} (hp : p ∈ c.baseSet) (z : M) :
    (p, z) ∈ c.chart.source ↔ (p, z) ∈ range (fun v => c.chart.symm (p, v)) := by
  constructor
  · intro h
    have he : c.chart (p, z) = (p, (c.chart (p, z)).2) :=
      Prod.ext (c.chart_fst _ h) rfl
    exact ⟨(c.chart (p, z)).2, (congrArg c.chart.symm he).symm.trans (c.chart.left_inv h)⟩
  · rintro ⟨v, he⟩
    have ht : (p, v) ∈ c.chart.target := c.target_eq.symm ▸ ⟨hp, trivial⟩
    exact he ▸ c.chart.map_target ht

example {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Model4 M]
    (c d : TopologicalMicrobundleChart Model4 (topologicalDiagonalSection (M := M))
      (topologicalDiagonalProjection (M := M))) (U : Opens M)
    (hc : U ≤ c.baseSet) (hd : U ≤ d.baseSet)
    (O : Opens U) (J : Set U) (hJ : IsCompact J) (hJO : J ⊆ O)
    (hR : ∀ y ∈ O, range (fun v => c.chart.symm (y.val, v)) =
      range (fun v => d.chart.symm (y.val, v)))
    (P : Opens U) (y : U) (hy : y ∈ P) :
    let inc (w : U) : c.baseSet := ⟨w.val, hc w.property⟩
    ∃ N : Set U, IsCompact N ∧ N ⊆ P ∧ ∃ V : Opens U, y ∈ V ∧ J ⊆ V ∧
      ∃ e : TopologicalMicrobundleChart Model4 (topologicalDiagonalSection (M := M))
        (topologicalDiagonalProjection (M := M)), e.baseSet = c.baseSet ∧
        (∀ p ∉ inc '' N, ∀ v, e.chart.symm (p.val, v) = c.chart.symm (p.val, v)) ∧
        ∀ w ∈ V, ∀ z : M, (w.val, z) ∈ e.chart.source ↔ (w.val, z) ∈ d.chart.source := by
  obtain ⟨N, hN, hNP, V, hV, e, he, hext, hcore⟩ :=
    exists_relative_diagonal_chart_with_target_core c d U hc hd O J hJ hJO hR P {y}
      isCompact_singleton (singleton_subset_iff.mpr hy)
  refine ⟨N, hN, hNP, V, hV (Or.inl (mem_singleton y)), fun _ hw => hV (Or.inr hw),
    e, he, hext, fun w hw z => ?_⟩
  rw [mem_source_iff_range e (he.symm ▸ hc w.property), mem_source_iff_range d (hd w.property),
    hcore w hw]
