import Continuation.KirbySiebenmannKisterCollar.NativeChart

/-! Membership in the true open source of the retargeted chart at a prescribed core point. -/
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
    (c : Fin 3 → TopologicalMicrobundleChart Model4 (topologicalDiagonalSection (M := M))
      (topologicalDiagonalProjection (M := M))) (b : ↥(⨅ i, (c i).baseSet)) :
    ∃ W : Opens ↥(⨅ i, (c i).baseSet), ∃ hb : b ∈ W,
      ∀ U : Opens W, (⟨b, hb⟩ : W) ∈ U → ∃ N : Set W, IsCompact N ∧ N ⊆ U ∧
        ∃ V : Opens W, (⟨b, hb⟩ : W) ∈ V ∧ (V : Set W) ⊆ N ∧ ∀ i j,
          let k (y : W) : (c i).baseSet :=
            ⟨y.val.val, iInf_le (fun l => (c l).baseSet) i y.val.property⟩
          ∃ d : TopologicalMicrobundleChart Model4 (topologicalDiagonalSection (M := M))
            (topologicalDiagonalProjection (M := M)), d.baseSet = (c i).baseSet ∧
            (∀ p ∉ k '' N, ∀ v, d.chart.symm (p.val, v) = (c i).chart.symm (p.val, v)) ∧
            ∀ y ∈ V, ∀ z : M, (y.val.val, z) ∈ d.chart.source ↔
              (y.val.val, z) ∈ (c j).chart.source := by
  obtain ⟨W, hb, h⟩ := exists_diagonal_chart_with_target_core c b
  refine ⟨W, hb, fun U hU => ?_⟩
  let y : W := ⟨b, hb⟩
  obtain ⟨N, hN, hNU, V, hV, hVN, hd⟩ := h U {y} isCompact_singleton (singleton_subset_iff.mpr hU)
  refine ⟨N, hN, hNU, V, hV (mem_singleton y), hVN, fun i j => ?_⟩
  obtain ⟨d, hd, hext, hcore⟩ := hd i j
  refine ⟨d, hd, hext, fun w hw z => ?_⟩
  have hi : w.val.val ∈ (c i).baseSet := iInf_le (fun l => (c l).baseSet) i w.val.property
  have hj : w.val.val ∈ (c j).baseSet := iInf_le (fun l => (c l).baseSet) j w.val.property
  rw [mem_source_iff_range d (hd.symm ▸ hi), mem_source_iff_range (c j) hj, hcore w hw]
