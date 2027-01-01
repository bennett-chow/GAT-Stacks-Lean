import Continuation.KirbySiebenmannKisterCollar.Extension
import Continuation.KirbySiebenmannKisterCollar.Replace

/-! Extend a change of one diagonal chart over its entire installed base. -/
noncomputable section
open Set Topology TopologicalSpace
namespace Smoothability
open IndexTheory.Donaldson

/-- A compactly supported retargeting on the overlap extends to an embedding over the
entire original source-chart base. Its fibers above the new core coincide, as subsets
of M × M, with those of the full target chart. Outside the embedded compact support the
map itself is the original source coordinate map at every model vector. -/
theorem exists_diagonal_whole_chart_extension {M : Type*} [TopologicalSpace M]
    [T2Space M] [ChartedSpace Model4 M]
    (c : Fin 3 → TopologicalMicrobundleChart Model4 (topologicalDiagonalSection (M := M))
      (topologicalDiagonalProjection (M := M))) (b : ↥(⨅ i, (c i).baseSet)) :
    ∃ W : Opens ↥(⨅ i, (c i).baseSet), b ∈ W ∧ ∀ (U : Opens W) (K : Set W),
      IsCompact K → K ⊆ U → ∃ N : Set W, IsCompact N ∧ N ⊆ U ∧
        ∃ V : Opens W, K ⊆ V ∧ (V : Set W) ⊆ N ∧ ∀ i j,
          let k (y : W) : (c i).baseSet :=
            ⟨y.val.val, iInf_le (fun l => (c l).baseSet) i y.val.property⟩
          ∃ Q : C((c i).baseSet × Model4, M × M), IsOpenEmbedding Q ∧
            (∀ z, (Q z).1 = z.1.val) ∧ (∀ p, Q (p, 0) = (p.val, p.val)) ∧
            (∀ p ∉ k '' N, ∀ v, Q (p, v) = (c i).chart.symm (p.val, v)) ∧
            ∀ y ∈ V, range (fun v => Q (k y, v)) =
              range (fun v => (c j).chart.symm (y.val.val, v)) := by
  let O : Opens M := ⨅ i, (c i).baseSet
  obtain ⟨W, hb, h⟩ := exists_local_diagonal_compatible_chart_extension c b
  refine ⟨W, hb, fun U K hK hKU => ?_⟩
  obtain ⟨N, hNc, _, hNU, V, hKV, hVN, hloc⟩ := h U K hK hKU
  refine ⟨N, hNc, hNU, V, hKV, hVN, fun i j => ?_⟩
  let k (y : W) : (c i).baseSet :=
    ⟨y.val.val, iInf_le (fun l => (c l).baseSet) i y.val.property⟩
  have hk : IsOpenEmbedding k := IsOpenEmbedding.of_comp k (c i).baseSet.isOpenEmbedding'
    (O.isOpenEmbedding'.comp W.isOpenEmbedding')
  let old : C((c i).baseSet × Model4, M × M) := ⟨fun z => ((c i).homeomorph.symm z).val,
    continuous_subtype_val.comp (c i).homeomorph.symm.continuous⟩
  have ho : IsOpenEmbedding old := (c i).totalSet.isOpenEmbedding'.comp
    (c i).homeomorph.symm.isOpenEmbedding
  obtain ⟨q, hq, hp, hz, hext, hcore⟩ := hloc i j
  obtain ⟨Q, hQ, hproj, houter, hinner⟩ := exists_openEmbedding_of_compact_replacement
    k hk Prod.fst Subtype.val Subtype.val_injective old ho
    (fun z => (c i).projection_homeomorph_symm z.1 z.2) q hq hp N hNc hext
  refine ⟨Q, hQ, hproj, ?_, houter, ?_⟩
  · intro p
    by_cases h : p ∈ range k
    · obtain ⟨y, rfl⟩ := h
      exact (hinner y 0).trans (hz y)
    · have hn : p ∉ k '' N := fun ⟨w, _, hw⟩ => h ⟨w, hw⟩
      exact (houter p hn 0).trans ((c i).homeomorph_symm_zero p)
  · intro y hy
    have he : (fun v => Q (k y, v)) = (fun v => q (y, v)) := funext (hinner y)
    exact (congrArg range he).trans (hcore y hy)

end Smoothability
