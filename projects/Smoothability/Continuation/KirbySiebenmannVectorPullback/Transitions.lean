import Continuation.KirbySiebenmannClassifierNaturality.Cover
import Continuation.KirbySiebenmannCechBar.Tangent

/-! A map of covering charts preserving every transition induces the same singular bar map. -/
noncomputable section
open CategoryTheory TopologicalSpace Opposite Set
namespace Smoothability
open TopologicalHomeomorphismFamily
variable {A B : TopCat.{0}} {X Y E ι κ : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [NormedAddCommGroup E] {s : C(A, X)} {π : C(X, A)} {t : C(B, Y)} {ρ : C(Y, B)}
  (N : Opens X) (T : Opens Y) (a : κ → TopologicalMicrobundleChart E s π)
  (b : ι → TopologicalMicrobundleChart E t ρ) (ha : ∀ i, (a i).FillsOverBase N)
  (hb : ∀ i, (b i).FillsOverBase T) (g : A ⟶ B) (r : κ → ι)
  (hr : ∀ i, MapsTo g (a i).baseSet (b (r i)).baseSet)

theorem chartCechBarMap_covered_transitions
    (ht : ∀ i j (x : A), x ∈ (a i).baseSet → x ∈ (a j).baseSet → ∀ v : E,
      ((a j).chart ((a i).chart.symm (x, v))).2 =
        ((b (r j)).chart ((b (r i)).chart.symm (g x, v))).2) :
    chartCechBarMap N a ha =
      singularCechCoveredMap g (fun i => (a i).baseSet) (fun i => (b i).baseSet) r hr ≫
        chartCechBarMap T b hb := by
  let W (i : κ) := (a i).baseSet
  let U (i : ι) := (b i).baseSet
  let f := singularCechCoveredMap g W U r hr
  apply (chartCechBarMap_reads (B := A) N a ha).unique
  intro n z i j hij u v
  let p := singularCechParameter W n z u
  let p' := singularCechParameter U n (f.app (op n) z) u
  let k (i : Fin (n.len + 1)) := (cechNerveComponent W n.len i p).1
  let k' (i : Fin (n.len + 1)) := (cechNerveComponent U n.len i p').1
  let y := cechNerveBase W n.len p
  let y' := cechNerveBase U n.len p'
  have hp : p' = cechCoveredNerveMap W U g r hr n.len p :=
    singularCechCoveredMap_eval g W U r hr _ _ _
  have hk (l : Fin (n.len + 1)) : k' l = r (k l) := by
    dsimp only [k', k]
    rw [hp, cechCoveredNerveMap_index]
  have hy : y' = g y := by
    dsimp only [y', y]
    rw [hp, cechCoveredNerveMap_base]
  have h := chartCechBarSimplex_arrow (B := B) T b hb n (f.app (op n) z) i j hij u v
  refine h.trans (congrArg (fun w : E => (u, w)) ?_)
  change ((b (k' j)).chart ((b (k' i)).chart.symm (y', v))).2 =
    ((a (k j)).chart ((a (k i)).chart.symm (y, v))).2
  rw [hk i, hk j, hy]
  exact (ht _ _ _ (cechNerveBase_mem W _ i p) (cechNerveBase_mem W _ j p) v).symm

end Smoothability
