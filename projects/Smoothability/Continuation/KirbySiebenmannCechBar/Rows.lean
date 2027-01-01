import Continuation.KirbySiebenmannClassifyingPair.Bar
import Continuation.KirbySiebenmannGlobalBundle.Transitions

/-! Bar simplices built from the genuine transitions over one whole-fiber chart overlap. -/
noncomputable section
open CategoryTheory TopologicalSpace Opposite
open scoped Simplicial
namespace Smoothability.TopologicalHomeomorphismFamily

universe u
variable {B X E : Type u} [TopologicalSpace B] [TopologicalSpace X]
  [NormedAddCommGroup E] {s : C(B, X)} {π : C(X, B)}

private def rowOfCocycle {G : Type u} [Group G] {n : ℕ} (T : Fin (n + 1) → Fin (n + 1) → G)
    (hid : ∀ i, T i i = 1) (hcomp : ∀ i j k, T j k * T i j = T i k) :
    ComposableArrows (SingleObj G) n where
  obj _ := SingleObj.star G
  map {i j} _ := T i j
  map_id i := hid i
  map_comp {i j k} _ _ := (hcomp i j k).symm

/-- A continuous simplex in a common base set gives a bar simplex by pulling back the
original forward and inverse fiber coordinate changes along the simplex. -/
def fullAtlasBarRow (N : Opens X) (n : SimplexCategory) (U : Opens B)
    (c : Fin (n.len + 1) → TopologicalMicrobundleChart E s π)
    (hc : ∀ i, (c i).FillsOverBase N) (hU : ∀ i, U ≤ (c i).baseSet)
    (b : C(SimplexCategory.toTop₀.obj n, U)) : (topBar E).obj (op n) :=
  let T i j := TopologicalMicrobundleChart.fullTransitionFamily N (c i) (c j) (hc i) (hc j)
    U (hU i) (hU j)
  rowOfCocycle (G := TopologicalHomeomorphismFamily (SimplexCategory.toTop₀.obj n) E)
    (n := n.len) (fun i j => pullback b (T i j)) (fun i => by
    rw [show T i i = 1 from TopologicalMicrobundleChart.fullTransitionFamily_self N _ _ U _]
    exact map_one _) fun i j k => by
      rw [← (pullback b).map_mul]
      exact congrArg (pullback b) (TopologicalMicrobundleChart.fullTransitionFamily_cocycle N
        (c i) (c j) (c k) (hc i) (hc j) (hc k) U (hU i) (hU j) (hU k))

theorem fullAtlasBarRow_apply (N : Opens X) (n : SimplexCategory) (U : Opens B)
    (c : Fin (n.len + 1) → TopologicalMicrobundleChart E s π)
    (hc : ∀ i, (c i).FillsOverBase N) (hU : ∀ i, U ≤ (c i).baseSet)
    (b : C(SimplexCategory.toTop₀.obj n, U)) (i j : Fin (n.len + 1)) (hij : i ≤ j)
    (t : SimplexCategory.toTop₀.obj n) (v : E) :
    let row : ComposableArrows (SingleObj ((simplicial E).obj (op n))) n.len :=
      fullAtlasBarRow N n U c hc hU b
    let arrow : TopologicalHomeomorphismFamily (SimplexCategory.toTop₀.obj n) E :=
      row.map (homOfLE hij)
    arrow.homeomorph (t, v) = (t, ((c j).chart ((c i).chart.symm ((b t).val, v))).2) := rfl

end Smoothability.TopologicalHomeomorphismFamily
