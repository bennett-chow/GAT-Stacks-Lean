import Continuation.KirbySiebenmannCechBar.Map

/-! The actual topological tangent neighborhood supplies all inputs of the Čech bar map. -/
noncomputable section
open CategoryTheory TopologicalSpace Set Opposite IndexTheory.Donaldson
open scoped Simplicial
namespace Smoothability
open TopologicalHomeomorphismFamily
universe u
variable {B : TopCat.{u}} {X E ι : Type u} [TopologicalSpace X] [NormedAddCommGroup E]
  {s : C(B, X)} {π : C(X, B)}

/-- The map records each original transition on every model vector at the ambient point
of every continuous simplex of the chart-cover nerve. -/
def ReadsWholeFiberTransitions (c : ι → TopologicalMicrobundleChart E s π)
    (f : singularCechDiagonal (fun i => (c i).baseSet) ⟶ topBar E) : Prop :=
  ∀ (n : SimplexCategory) (x : (singularCechDiagonal (fun i => (c i).baseSet)).obj (op n))
    (i j : Fin (n.len + 1)) (hij : i ≤ j) (t : SimplexCategory.toTop₀.obj n) (v : E),
    let U := fun i => (c i).baseSet
    let z := singularCechParameter (B := B) U n x
    let y := cechNerveBase U n.len (z t)
    let a := fun k => (cechNerveComponent U n.len k (z t)).1
    let row : ComposableArrows (SingleObj ((simplicial E).obj (op n))) n.len := f.app (op n) x
    let arrow : TopologicalHomeomorphismFamily (SimplexCategory.toTop₀.obj n) E :=
      row.map (homOfLE hij)
    arrow.homeomorph (t, v) = (t, ((c (a j)).chart ((c (a i)).chart.symm (y, v))).2)

theorem chartCechBarMap_reads (N : Opens X) (c : ι → TopologicalMicrobundleChart E s π)
    (hc : ∀ i, (c i).FillsOverBase N) : ReadsWholeFiberTransitions c (chartCechBarMap N c hc) :=
  chartCechBarSimplex_arrow N c hc

theorem ReadsWholeFiberTransitions.unique {c : ι → TopologicalMicrobundleChart E s π}
    {f g : singularCechDiagonal (fun i => (c i).baseSet) ⟶ topBar E}
    (hf : ReadsWholeFiberTransitions c f) (hg : ReadsWholeFiberTransitions c g) : f = g := by
  apply NatTrans.ext
  funext n
  ext x
  apply chartBar_ext
  intro i j hij t v
  exact (hf n.unop x i j hij t v).trans (hg n.unop x i j hij t v).symm

private theorem exists_reading_map (N : Opens X) (c : ι → TopologicalMicrobundleChart E s π)
    (hc : ∀ i, (c i).FillsOverBase N) :
    ∃ f : singularCechDiagonal (B := B) (fun i => (c i).baseSet) ⟶ topBar E,
      ReadsWholeFiberTransitions (B := B) c f :=
  ⟨chartCechBarMap (B := B) N c hc, chartCechBarMap_reads (B := B) N c hc⟩

variable (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace Model4 M]

/-- The original diagonal tangent on a compact topological four-manifold admits a
cover of filling charts and an actual TOP bar map from their singular Čech diagonal.
Every arrow evaluates to the original fiber-coordinate transition at the ambient point. -/
theorem exists_tangent_chartCechBarMap :
    ∃ N : Opens (M × M), (∀ y : M, (y, y) ∈ N) ∧
    ∃ c : M → TopologicalMicrobundleChart Model4 (topologicalDiagonalSection (M := M))
        (topologicalDiagonalProjection (M := M)),
      (∀ i, i ∈ (c i).baseSet) ∧ (∀ i, (c i).FillsOverBase N) ∧
      ∃ f : singularCechDiagonal (B := TopCat.of M) (fun i => (c i).baseSet) ⟶ topBar Model4,
        ReadsWholeFiberTransitions (B := TopCat.of M) c f := by
  obtain ⟨N, hN, h⟩ := exists_diagonal_full_fiber_bundle_neighborhood (M := M)
  choose c hmem hfill using h
  have hc (i : M) : (c i).FillsOverBase N := hfill i
  exact ⟨N, hN, c, hmem, hc, exists_reading_map (B := TopCat.of M) N c hc⟩

end Smoothability
