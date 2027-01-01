import Continuation.KirbySiebenmannKisterCollar.NativeChart
import Continuation.KirbySiebenmannOverlapOrientation.Orientation

/-! The true transition on the entire image of a base-dependent shrunken chart. -/
noncomputable section
open Set Topology TopologicalSpace
namespace Smoothability
open IndexTheory.Donaldson

/-- Whenever the whole chosen source parametrization lies inside the target chart, the
literal coordinate change gives a jointly continuous embedding family. Full equality
of the original fiber images and an onto source parametrization imply an onto transition. -/
theorem exists_true_diagonal_transition_on_image {M : Type*} [TopologicalSpace M]
    (c d : TopologicalMicrobundleChart Model4 (topologicalDiagonalSection (M := M))
      (topologicalDiagonalProjection (M := M))) (U : Opens M)
    (hc : U ≤ c.baseSet) (hd : U ≤ d.baseSet) (W : Opens U)
    (L : C(W, C(Model4, Model4))) (hL : ∀ y, IsOpenEmbedding (L y) ∧ L y 0 = 0)
    (hdom : ∀ (y : W) v, c.chart.symm (y.val.val, L y v) ∈ d.chart.source) :
    ∃ g : C(W, C(Model4, Model4)), (∀ y, IsOpenEmbedding (g y) ∧ g y 0 = 0) ∧
      (∀ (y : W) v, d.chart.symm (y.val.val, g y v) = c.chart.symm (y.val.val, L y v)) ∧
      ∀ y : W, Function.Surjective (L y) →
        range (fun v => c.chart.symm (y.val.val, v)) =
          range (fun v => d.chart.symm (y.val.val, v)) →
          Function.Surjective (g y) := by
  let k (y : W) : c.baseSet := ⟨y.val.val, hc y.val.property⟩
  let l (y : W) : d.baseSet := ⟨y.val.val, hd y.val.property⟩
  let Q (z : W × Model4) := (c.homeomorph.symm (k z.1, L z.1 z.2)).val
  have hk : Continuous k := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  have hQ : Continuous Q := continuous_subtype_val.comp (c.homeomorph.symm.continuous.comp
    ((hk.comp continuous_fst).prodMk (ContinuousMap.continuous_uncurry_of_continuous L)))
  let V : C(W × Model4, Model4) := ⟨fun z => (d.chart (Q z)).2,
    (d.chart.continuousOn.comp_continuous hQ (fun z => hdom z.1 z.2)).snd⟩
  let g := V.curry
  have hcoord (y : W) (v : Model4) : d.chart (Q (y, v)) = (y.val.val, g y v) :=
    Prod.ext ((d.chart_fst _ (hdom y v)).trans (c.projection_homeomorph_symm (k y) (L y v))) rfl
  have he (y : W) (v : Model4) :
      d.chart.symm (y.val.val, g y v) = c.chart.symm (y.val.val, L y v) :=
    (congrArg d.chart.symm (hcoord y v)).symm.trans (d.chart.left_inv (hdom y v))
  refine ⟨g, fun y => ⟨?_, ?_⟩, he, ?_⟩
  · have hcomp : (d.diagonalFiberMap (l y)) ∘ g y = (c.diagonalFiberMap (k y)) ∘ L y :=
      funext (fun x => congrArg Prod.snd (he y x))
    exact IsOpenEmbedding.of_comp (g y) (d.isOpenEmbedding_diagonalFiberMap (l y))
      (hcomp.symm ▸ (c.isOpenEmbedding_diagonalFiberMap (k y)).comp (hL y).1)
  · change (d.chart ((c.homeomorph.symm (k y, L y 0)).val)).2 = 0
    rw [(hL y).2, c.homeomorph_symm_zero, d.chart_section _ (l y).property]
  · intro y hon hR v
    have hmem : d.chart.symm (y.val.val, v) ∈ range (fun x => c.chart.symm (y.val.val, x)) :=
      hR.symm ▸ ⟨v, rfl⟩
    obtain ⟨x, hx⟩ := hmem
    obtain ⟨z, hz⟩ := hon x
    refine ⟨z, (d.isOpenEmbedding_diagonalFiberMap (l y)).injective ?_⟩
    exact congrArg Prod.snd ((he y z).trans
      ((congrArg (fun u => c.chart.symm (y.val.val, u)) hz).trans hx))

end Smoothability
