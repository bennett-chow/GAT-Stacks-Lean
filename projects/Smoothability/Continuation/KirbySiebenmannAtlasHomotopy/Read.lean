import Continuation.KirbySiebenmannAtlasHomotopy.Refinement

/-! Read the original coordinate labels in refined atlas bar maps. -/
noncomputable section
open CategoryTheory Opposite Set TopologicalSpace
open scoped Simplicial
namespace Smoothability
open TopologicalHomeomorphismFamily
universe u
variable {B : TopCat.{u}} {X E κ ι μ : Type u} [TopologicalSpace X] [NormedAddCommGroup E]
  {s : C(B, X)} {π : C(X, B)}

def refinedChartCechBarMap (W : κ → Opens B) (N : Opens X)
    (a : ι → TopologicalMicrobundleChart E s π)
    (ha : ∀ i, (a i).FillsOverBase N) (r : κ → ι) (hr : ∀ i, W i ≤ (a (r i)).baseSet) :
    singularCechDiagonal W ⟶ topBar E :=
  singularCechRefinement W (fun i => (a i).baseSet) r hr ≫ chartCechBarMap (B := B) N a ha

theorem refinedChartCechBar_arrow (W : κ → Opens B) (N : Opens X)
    (a : ι → TopologicalMicrobundleChart E s π) (ha : ∀ i, (a i).FillsOverBase N)
    (r : κ → ι) (hr : ∀ i, W i ≤ (a (r i)).baseSet) (n : SimplexCategory)
    (x : (singularCechDiagonal W).obj (op n)) (i j : Fin (n.len + 1)) (hij : i ≤ j)
    (t : SimplexCategory.toTop₀.obj n) (v : E) :
    let z := singularCechParameter W n x t
    let y := cechNerveBase W n.len z
    let k := fun l => (cechNerveComponent W n.len l z).1
    (chartBarArrow ((refinedChartCechBarMap W N a ha r hr).app (op n) x) i j hij).homeomorph
      (t, v) = (t, ((a (r (k j))).chart ((a (r (k i))).chart.symm (y, v))).2) := by
  have he := chartCechBarSimplex_arrow (B := B) N a ha n
    ((singularCechRefinement W (fun l => (a l).baseSet) r hr).app (op n) x) i j hij t v
  dsimp only at he ⊢
  refine he.trans ?_
  let U := fun l => (a l).baseSet
  let z := singularCechParameter U n ((singularCechRefinement W U r hr).app (op n) x) t
  change (t, ((a (cechNerveComponent U n.len j z).1).chart
    ((a (cechNerveComponent U n.len i z).1).chart.symm (cechNerveBase U n.len z, v))).2) = _
  dsimp only [z]
  rw [singularCechRefinement_base W U r hr n x t, singularCechRefinement_index W U r hr n x i t,
    singularCechRefinement_index W U r hr n x j t]

/-- Equality of all coordinate changes on an actual common refinement yields equality
of the two original classifying maps after their genuine refinement morphisms. -/
theorem refinedChartCechBarMap_eq_of_changes (W : κ → Opens B) (N T : Opens X)
    (a : ι → TopologicalMicrobundleChart E s π) (b : μ → TopologicalMicrobundleChart E s π)
    (ha : ∀ i, (a i).FillsOverBase N) (hb : ∀ i, (b i).FillsOverBase T)
    (r : κ → ι) (q : κ → μ) (hr : ∀ i, W i ≤ (a (r i)).baseSet)
    (hq : ∀ i, W i ≤ (b (q i)).baseSet)
    (hcoord : ∀ i j (y : B), y ∈ W i → y ∈ W j → ∀ v : E,
      (a (r j)).chart ((a (r i)).chart.symm (y, v)) =
        (b (q j)).chart ((b (q i)).chart.symm (y, v))) :
    refinedChartCechBarMap W N a ha r hr = refinedChartCechBarMap W T b hb q hq := by
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  intro x
  apply chartBar_ext
  intro i j hij t v
  let z := singularCechParameter W n.unop x t
  let idx (l : Fin (n.unop.len + 1)) := (cechNerveComponent W n.unop.len l z).1
  have hc := hcoord (idx i) (idx j) (cechNerveBase W n.unop.len z)
    (cechNerveBase_mem W n.unop.len i z) (cechNerveBase_mem W n.unop.len j z) v
  refine (refinedChartCechBar_arrow W N a ha r hr n.unop x i j hij t v).trans ?_
  refine Eq.trans ?_ (refinedChartCechBar_arrow W T b hb q hq n.unop x i j hij t v).symm
  exact congrArg (fun w : B × E => (t, w.2)) hc

end Smoothability
