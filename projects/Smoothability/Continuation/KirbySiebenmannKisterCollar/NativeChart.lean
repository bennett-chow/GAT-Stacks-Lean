import Continuation.KirbySiebenmannKisterCollar.WholeChart

/-! Realize a compatible whole-chart modification as an actual diagonal microbundle chart. -/
noncomputable section
open Set Topology TopologicalSpace
namespace Smoothability

/-- A full-model jointly open parametrization of an original section over an open base
gives an actual microbundle chart with precisely this total-space image. -/
theorem TopologicalMicrobundleChart.exists_of_open_parametrization {B X F : Type*}
    [TopologicalSpace B] [TopologicalSpace X] [TopologicalSpace F] [Zero F]
    (s : C(B, X)) (π : C(X, B)) (U : Opens B) [Nonempty U]
    (Q : C(U × F, X)) (hQ : IsOpenEmbedding Q) (hπ : ∀ z, π (Q z) = z.1.val)
    (hz : ∀ y : U, Q (y, 0) = s y.val) :
    ∃ c : TopologicalMicrobundleChart F s π, c.baseSet = U ∧
      c.chart.source = range Q ∧ ∀ (y : U) v, c.chart.symm (y.val, v) = Q (y, v) := by
  let k := Prod.map (Subtype.val : U → B) (@id F)
  have hk : IsOpenEmbedding k := U.isOpenEmbedding'.prodMap .id
  let src := hQ.toOpenPartialHomeomorph Q
  let dst := hk.toOpenPartialHomeomorph k
  let T := src.symm.trans dst
  have hsource : T.source = range Q := by
    change src.target ∩ src.symm ⁻¹' dst.source = _
    rw [show dst.source = univ from hk.toOpenPartialHomeomorph_source k, preimage_univ, inter_univ]
    exact hQ.toOpenPartialHomeomorph_target Q
  have hkR : range k = (U : Set B) ×ˢ (univ : Set F) := by
    ext z
    constructor
    · rintro ⟨⟨y, v⟩, rfl⟩
      exact ⟨y.property, trivial⟩
    · rintro ⟨hy, _⟩
      exact ⟨(⟨z.1, hy⟩, z.2), rfl⟩
  have htarget : T.target = (U : Set B) ×ˢ (univ : Set F) := by
    change dst.target ∩ dst.symm ⁻¹' src.source = _
    rw [show src.source = univ from hQ.toOpenPartialHomeomorph_source Q, preimage_univ, inter_univ]
    exact (hk.toOpenPartialHomeomorph_target k).trans hkR
  have hcoord (z : U × F) : T (Q z) = (z.1.val, z.2) := by
    change dst (src.symm (Q z)) = _
    rw [show src.symm (Q z) = z from hQ.toOpenPartialHomeomorph_left_inv Q]
    exact congrFun (hk.toOpenPartialHomeomorph_apply k) z
  let c : TopologicalMicrobundleChart F s π :=
    { baseSet := U
      chart := T
      target_eq := htarget
      section_mem_source := fun b hb => hsource.symm ▸ ⟨(⟨b, hb⟩, 0), hz ⟨b, hb⟩⟩
      chart_section := fun b hb => (congrArg T (hz ⟨b, hb⟩)).symm.trans (hcoord (⟨b, hb⟩, 0))
      chart_fst := by
        intro x hx
        obtain ⟨z, rfl⟩ := hsource ▸ hx
        exact (congrArg Prod.fst (hcoord z)).trans (hπ z).symm }
  refine ⟨c, rfl, hsource, fun y v => ?_⟩
  change T.symm (y.val, v) = Q (y, v)
  rw [← hcoord (y, v)]
  exact T.left_inv (hsource.symm ▸ ⟨(y, v), rfl⟩)

open IndexTheory.Donaldson

/-- Over its original full base, an actual diagonal chart can be replaced by another actual
diagonal chart. Its inverse parametrization agrees at every model vector off compact support
and its fibers over the new open core coincide with those of the original target chart. -/
theorem exists_diagonal_chart_with_target_core {M : Type*} [TopologicalSpace M]
    [T2Space M] [ChartedSpace Model4 M]
    (c : Fin 3 → TopologicalMicrobundleChart Model4 (topologicalDiagonalSection (M := M))
      (topologicalDiagonalProjection (M := M))) (b : ↥(⨅ i, (c i).baseSet)) :
    ∃ W : Opens ↥(⨅ i, (c i).baseSet), b ∈ W ∧ ∀ (U : Opens W) (K : Set W),
      IsCompact K → K ⊆ U → ∃ N : Set W, IsCompact N ∧ N ⊆ U ∧
        ∃ V : Opens W, K ⊆ V ∧ (V : Set W) ⊆ N ∧ ∀ i j,
          let k (y : W) : (c i).baseSet :=
            ⟨y.val.val, iInf_le (fun l => (c l).baseSet) i y.val.property⟩
          ∃ d : TopologicalMicrobundleChart Model4 (topologicalDiagonalSection (M := M))
            (topologicalDiagonalProjection (M := M)), d.baseSet = (c i).baseSet ∧
            (∀ p ∉ k '' N, ∀ v, d.chart.symm (p.val, v) = (c i).chart.symm (p.val, v)) ∧
            ∀ y ∈ V, range (fun v => d.chart.symm (y.val.val, v)) =
              range (fun v => (c j).chart.symm (y.val.val, v)) := by
  obtain ⟨W, hb, h⟩ := exists_diagonal_whole_chart_extension c b
  refine ⟨W, hb, fun U K hK hKU => ?_⟩
  obtain ⟨N, hN, hNU, V, hKV, hVN, hi⟩ := h U K hK hKU
  refine ⟨N, hN, hNU, V, hKV, hVN, fun i j => ?_⟩
  let k (y : W) : (c i).baseSet :=
    ⟨y.val.val, iInf_le (fun l => (c l).baseSet) i y.val.property⟩
  let : Nonempty (c i).baseSet := ⟨k ⟨b, hb⟩⟩
  obtain ⟨Q, hQ, hproj, hz, hext, hcore⟩ := hi i j
  obtain ⟨d, hd, _, hcoord⟩ := TopologicalMicrobundleChart.exists_of_open_parametrization
    (topologicalDiagonalSection (M := M)) topologicalDiagonalProjection (c i).baseSet Q hQ hproj hz
  refine ⟨d, hd, fun p hp v => (hcoord p v).trans (hext p hp v), fun y hy => ?_⟩
  have hg : (fun v => d.chart.symm (y.val.val, v)) = (fun v => Q (k y, v)) :=
    funext (hcoord (k y))
  exact (congrArg range hg).trans (hcore y hy)

end Smoothability
