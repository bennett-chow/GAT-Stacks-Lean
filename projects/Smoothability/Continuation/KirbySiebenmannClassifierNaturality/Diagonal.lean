import Continuation.KirbySiebenmannClassifierNaturality.Cover
import Continuation.KirbySiebenmannHomeomorphismNaturality.Pullback
import Continuation.KirbySiebenmannCechBar.Tangent

/-! The map of original chart-cover nerves carries the literal pulled-back diagonal transitions. -/
noncomputable section
open CategoryTheory Opposite Set TopologicalSpace
open scoped Simplicial
namespace Smoothability
open IndexTheory.Donaldson TopologicalHomeomorphismFamily
variable {M P : Type} [TopologicalSpace M] [TopologicalSpace P]
  {E ι : Type} [NormedAddCommGroup E] (e : M ≃ₜ P)

abbrev classifierBaseHom : TopCat.of M ⟶ TopCat.of P := TopCat.ofHom ⟨e, e.continuous⟩

private theorem pullback_chart_transition
    (c c' : TopologicalMicrobundleChart E (topologicalDiagonalSection (M := P))
      (topologicalDiagonalProjection (M := P))) (y : M) (v : E) :
    ((c'.pullbackDiagonalHomeomorph e).chart ((c.pullbackDiagonalHomeomorph e).chart.symm
      (y, v))).2 = (c'.chart (c.chart.symm (e y, v))).2 := by
  let z := c.chart.symm (e y, v)
  change (c'.chart (e (e.symm z.1), e (e.symm z.2))).2 = (c'.chart z).2
  simp only [e.apply_symm_apply]

/-- Pulling the original diagonal atlas back along e × e and then forming its chart map
equals applying the cover map over e followed by the original chart map. -/
theorem chartCechBarMap_pullbackDiagonal (T : Opens (P × P))
    (c : ι → TopologicalMicrobundleChart E (topologicalDiagonalSection (M := P))
      (topologicalDiagonalProjection (M := P))) (hc : ∀ i, (c i).FillsOverBase T) :
    chartCechBarMap (B := TopCat.of M) (E := E) (s := topologicalDiagonalSection (M := M))
        (π := topologicalDiagonalProjection (M := M)) (homeomorphPullbackDiagonalNeighborhood e T)
        (fun i => (c i).pullbackDiagonalHomeomorph e)
        (fun i => (c i).pullbackDiagonalHomeomorph_fills T (hc i) e) =
      singularCechCoveredMap (classifierBaseHom e)
        (fun i => ((c i).pullbackDiagonalHomeomorph e).baseSet) (fun i => (c i).baseSet)
        id (fun _ _ hx => hx) ≫ chartCechBarMap (B := TopCat.of P) (E := E)
          (s := topologicalDiagonalSection (M := P)) (π := topologicalDiagonalProjection (M := P))
          T c hc := by
  let U (i : ι) := (c i).baseSet
  let b (i : ι) := (c i).pullbackDiagonalHomeomorph e
  let W (i : ι) := (b i).baseSet
  let g := classifierBaseHom e
  have hr (i : ι) : MapsTo g (W i) (U (id i)) := fun _ hx => hx
  let r := singularCechCoveredMap g W U id hr
  have hleft := chartCechBarMap_reads (B := TopCat.of M) (E := E)
    (s := topologicalDiagonalSection (M := M)) (π := topologicalDiagonalProjection (M := M))
    (homeomorphPullbackDiagonalNeighborhood e T) b
    (fun i => (c i).pullbackDiagonalHomeomorph_fills T (hc i) e)
  refine ReadsWholeFiberTransitions.unique (B := TopCat.of M) (E := E) (c := b) hleft ?_
  intro n x i j hij t v
  let z := singularCechParameter (B := TopCat.of M) W n x t
  let z' := singularCechParameter (B := TopCat.of P) U n (r.app (op n) x) t
  have he := chartCechBarSimplex_arrow (B := TopCat.of P) (E := E)
    (s := topologicalDiagonalSection (M := P)) (π := topologicalDiagonalProjection (M := P))
    T c hc n (r.app (op n) x) i j hij t v
  refine he.trans ?_
  let k (i : Fin (n.len + 1)) := (cechNerveComponent (X := TopCat.of M) W n.len i z).1
  let k' (i : Fin (n.len + 1)) := (cechNerveComponent (X := TopCat.of P) U n.len i z').1
  let y := cechNerveBase (X := TopCat.of M) W n.len z
  let y' := cechNerveBase (X := TopCat.of P) U n.len z'
  have hz : z' = cechCoveredNerveMap W U g id hr n.len z :=
    singularCechCoveredMap_eval g W U id hr n x t
  have hk (l : Fin (n.len + 1)) : k' l = k l := by
    dsimp only [k', k]
    rw [hz, cechCoveredNerveMap_index]
    rfl
  have hy : y' = e y := by
    dsimp only [y', y]
    rw [hz, cechCoveredNerveMap_base]
    rfl
  have hf : ((c (k' j)).chart ((c (k' i)).chart.symm (y', v))).2 =
      ((b (k j)).chart ((b (k i)).chart.symm (y, v))).2 := by
    rw [hk j, hk i, hy]
    exact (pullback_chart_transition e _ _ _ _).symm
  exact congrArg (fun w : E => (t, w)) hf

end Smoothability
