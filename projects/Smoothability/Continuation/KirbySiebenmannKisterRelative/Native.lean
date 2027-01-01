import Continuation.KirbySiebenmannKisterRelative.Local

/-! Relative modification of a native full-base diagonal chart over arbitrary compact cores. -/
noncomputable section
open Set Topology TopologicalSpace
namespace Smoothability
open IndexTheory.Donaldson

/-- A source chart can be made into the full target chart over a new compact core and
retains already correct whole target fibers near the protected compact core. The new native
chart is defined over the entire old base. Off compact support inside the prescribed update
patch, its whole inverse parametrization is the old one. -/
theorem exists_relative_diagonal_chart_with_target_core {M : Type*} [TopologicalSpace M]
    [T2Space M] [ChartedSpace Model4 M]
    (c d : TopologicalMicrobundleChart Model4 (topologicalDiagonalSection (M := M))
      (topologicalDiagonalProjection (M := M))) (U : Opens M)
    (hc : U ≤ c.baseSet) (hd : U ≤ d.baseSet)
    (O : Opens U) (J : Set U) (hJ : IsCompact J) (hJO : J ⊆ O)
    (hR : ∀ y ∈ O, range (fun v => c.chart.symm (y.val, v)) =
      range (fun v => d.chart.symm (y.val, v)))
    (P : Opens U) (K : Set U) (hK : IsCompact K) (hKP : K ⊆ P) :
    let inc (y : U) : c.baseSet := ⟨y.val, hc y.property⟩
    ∃ N : Set U, IsCompact N ∧ N ⊆ P ∧ ∃ V : Opens U, K ∪ J ⊆ V ∧
      ∃ e : TopologicalMicrobundleChart Model4 (topologicalDiagonalSection (M := M))
        (topologicalDiagonalProjection (M := M)), e.baseSet = c.baseSet ∧
        (∀ p ∉ inc '' N, ∀ v, e.chart.symm (p.val, v) = c.chart.symm (p.val, v)) ∧
        ∀ y ∈ V, range (fun v => e.chart.symm (y.val, v)) =
          range (fun v => d.chart.symm (y.val, v)) := by
  let inc (y : U) : c.baseSet := ⟨y.val, hc y.property⟩
  obtain ⟨W, hW, r, hr, ht⟩ := exists_compact_diagonal_transition_tube c d U hc hd
    (K ∪ J) (hK.union hJ)
  let π : W → U := Subtype.val
  let K' := π ⁻¹' K
  let J' := π ⁻¹' J
  have hK' : IsCompact K' := by
    change IsCompact ((Subtype.val : W → U) ⁻¹' K)
    rw [IsEmbedding.subtypeVal.isCompact_iff, image_preimage_eq_of_subset
      (show K ⊆ range (Subtype.val : W → U) from fun y hy => ⟨⟨y, hW (Or.inl hy)⟩, rfl⟩)]
    exact hK
  have hJ' : IsCompact J' := by
    change IsCompact ((Subtype.val : W → U) ⁻¹' J)
    rw [IsEmbedding.subtypeVal.isCompact_iff, image_preimage_eq_of_subset
      (show J ⊆ range (Subtype.val : W → U) from fun y hy => ⟨⟨y, hW (Or.inr hy)⟩, rfl⟩)]
    exact hJ
  let OW : Opens W := ⟨π ⁻¹' O, O.isOpen.preimage continuous_subtype_val⟩
  let PW : Opens W := ⟨π ⁻¹' P, P.isOpen.preimage continuous_subtype_val⟩
  obtain ⟨N, hN, hNP, V, hKV, q, hq, hp, hz, hext, hcore⟩ :=
    exists_relative_diagonal_local_chart_extension c d U hc hd W r hr ht OW J' hJ'
      (fun _ hy => hJO hy) (fun y hy => hR y.val hy) PW K' hK' (fun _ hy => hKP hy)
  let V' : Opens U := ⟨π '' V, W.isOpenEmbedding'.isOpenMap _ V.isOpen⟩
  have hV' : K ∪ J ⊆ V' := by
    intro y hy
    let w : W := ⟨y, hW hy⟩
    exact ⟨w, hKV (show w ∈ K' ∪ J' from hy), rfl⟩
  refine ⟨π '' N, hN.image continuous_subtype_val, ?_, V', hV', ?_⟩
  · rintro _ ⟨w, hw, rfl⟩
    exact hNP hw
  let k (w : W) := inc w.val
  have hk : IsOpenEmbedding k := IsOpenEmbedding.of_comp k c.baseSet.isOpenEmbedding'
    (U.isOpenEmbedding'.comp W.isOpenEmbedding')
  let old : C(c.baseSet × Model4, M × M) := ⟨fun z => (c.homeomorph.symm z).val,
    continuous_subtype_val.comp c.homeomorph.symm.continuous⟩
  have ho : IsOpenEmbedding old :=
    c.totalSet.isOpenEmbedding'.comp c.homeomorph.symm.isOpenEmbedding
  obtain ⟨Q, hQ, hproj, houter, hinner⟩ := exists_openEmbedding_of_compact_replacement
    k hk Prod.fst Subtype.val Subtype.val_injective old ho
    (fun z => c.projection_homeomorph_symm z.1 z.2) q hq hp N hN hext
  have hzero (p : c.baseSet) : Q (p, 0) = (p.val, p.val) := by
    by_cases hh : p ∈ range k
    · obtain ⟨w, rfl⟩ := hh
      exact (hinner w 0).trans (hz w)
    · exact (houter p (fun ⟨w, _, hw⟩ => hh ⟨w, hw⟩) 0).trans (c.homeomorph_symm_zero p)
  cases isEmpty_or_nonempty c.baseSet with
  | inl h =>
    let := h
    exact ⟨c, rfl, fun _ _ _ => rfl, fun y _ => isEmptyElim (inc y)⟩
  | inr h =>
    let := h
    obtain ⟨e, he, _, hcoord⟩ := TopologicalMicrobundleChart.exists_of_open_parametrization
      (topologicalDiagonalSection (M := M)) topologicalDiagonalProjection c.baseSet Q hQ hproj hzero
    refine ⟨e, he, ?_, ?_⟩
    · intro p hh v
      have hn : p ∉ k '' N := fun ⟨w, hw, he'⟩ => hh ⟨w.val, ⟨w, hw, rfl⟩, he'⟩
      exact (hcoord p v).trans (houter p hn v)
    · rintro _ ⟨w, hw, rfl⟩
      have he' (v : Model4) : e.chart.symm (w.val.val, v) = q (w, v) :=
        (hcoord (k w) v).trans (hinner w v)
      exact (congrArg range (funext he')).trans (hcore w hw)

end Smoothability
