import Continuation.KirbySiebenmannAtlasHomotopy.CoverHomotopy
import Continuation.KirbySiebenmannAtlasHomotopy.Read

/-! The two filling atlases give homotopic classifying maps on every common refinement. -/
noncomputable section
open CategoryTheory Opposite Set TopologicalSpace
open scoped Simplicial
namespace Smoothability
open TopologicalHomeomorphismFamily
universe u
variable {B : TopCat.{u}} {X E κ ι μ : Type u} [TopologicalSpace X] [NormedAddCommGroup E]
  {s : C(B, X)} {π : C(X, B)}

private def homotopyPostcompose {X Y Z : SSet.{u}} {f g : X ⟶ Y} (H : SSet.Homotopy f g)
    (l : Y ⟶ Z) : SSet.Homotopy (f ≫ l) (g ≫ l) where
  h := H.h ≫ l
  h₀ := (Category.assoc _ _ _).symm.trans (congrArg (· ≫ l) H.h₀)
  h₁ := (Category.assoc _ _ _).symm.trans (congrArg (· ≫ l) H.h₁)
  rel := by
    apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    intro z
    exact False.elim z.1.2

/-- A common refinement of two actual whole-fiber atlases gives a simplicial homotopy of
the two inherited classifying maps. Both are the published chart maps composed with the
specified refinement morphisms. Every intermediate label uses those same filling charts. -/
def chartCechBarHomotopyOnRefinement (W : κ → Opens B) (N : Opens X)
    (a : ι → TopologicalMicrobundleChart E s π) (b : μ → TopologicalMicrobundleChart E s π)
    (ha : ∀ i, (a i).FillsOverBase N) (hb : ∀ i, (b i).FillsOverBase N)
    (r : κ → ι) (q : κ → μ) (hr : ∀ i, W i ≤ (a (r i)).baseSet)
    (hq : ∀ i, W i ≤ (b (q i)).baseSet) :
    SSet.Homotopy (refinedChartCechBarMap W N a ha r hr)
      (refinedChartCechBarMap W N b hb q hq) := by
  classical
  let c : ι ⊕ μ → TopologicalMicrobundleChart E s π := Sum.elim a b
  have hc (i : ι ⊕ μ) : (c i).FillsOverBase N := by
    cases i with
    | inl i => exact ha i
    | inr i => exact hb i
  let U := fun i => (c i).baseSet
  let m (t : Fin 2) (i : κ) : ι ⊕ μ := if t = 0 then .inl (r i) else .inr (q i)
  have hm (t : Fin 2) (i : κ) : W i ≤ U (m t i) := by
    by_cases ht : t = 0
    · rw [show m t i = Sum.inl (r i) from ite_eq_left ht]
      exact hr i
    · rw [show m t i = Sum.inr (q i) from ite_eq_right ht]
      exact hq i
  let F := chartCechBarMap (B := B) N c hc
  have he₀ : refinedChartCechBarMap W N a ha r hr =
      singularCechRefinement W U (m 0) (hm 0) ≫ F :=
    refinedChartCechBarMap_eq_of_changes W N N a c ha hc r (m 0) hr (hm 0)
      (fun _ _ _ _ _ _ => rfl)
  have he₁ : refinedChartCechBarMap W N b hb q hq =
      singularCechRefinement W U (m 1) (hm 1) ≫ F :=
    refinedChartCechBarMap_eq_of_changes W N N b c hb hc q (m 1) hq (hm 1)
      (fun _ _ _ _ _ _ => rfl)
  rw [he₀, he₁]
  exact homotopyPostcompose (singularCechRefinementHomotopy W U m hm) F

end Smoothability
