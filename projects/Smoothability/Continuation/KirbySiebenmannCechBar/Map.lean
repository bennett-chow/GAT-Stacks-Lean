import Continuation.KirbySiebenmannCechBar.Diagonal

/-! The simplicial map from the actual singular Čech diagonal to the original TOP bar. -/
noncomputable section
open CategoryTheory Opposite TopologicalSpace
open scoped Simplicial
namespace Smoothability
open TopologicalHomeomorphismFamily
universe u
variable {E : Type u} [NormedAddCommGroup E]

abbrev chartBarArrow {n : SimplexCategory} (x : (topBar E).obj (op n))
    (i j : Fin (n.len + 1)) (hij : i ≤ j) :
    TopologicalHomeomorphismFamily (SimplexCategory.toTop₀.obj n) E :=
  let row : ComposableArrows (SingleObj ((simplicial E).obj (op n))) n.len := x
  row.map (homOfLE hij)

theorem chartBar_ext {n : SimplexCategory} {x y : (topBar E).obj (op n)}
    (h : ∀ i j (hij : i ≤ j) (t : SimplexCategory.toTop₀.obj n) (v : E),
      (chartBarArrow x i j hij).homeomorph (t, v) = (chartBarArrow y i j hij).homeomorph (t, v)) :
    x = y := by
  apply ComposableArrows.ext (F := x) (G := y) (fun _ => rfl)
  intro i hi
  change i < n.len at hi
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  apply TopologicalHomeomorphismFamily.ext
  rintro ⟨t, v⟩
  exact h ⟨i, Nat.lt_succ_of_lt hi⟩ ⟨i + 1, Nat.succ_lt_succ hi⟩ (by exact Nat.le_succ i) t v

theorem chartBar_map_arrow {m n : SimplexCategory} (θ : m ⟶ n) (x : (topBar E).obj (op n))
    (i j : Fin (m.len + 1)) (hij : i ≤ j) (t : SimplexCategory.toTop₀.obj m) (v : E) :
    (chartBarArrow ((topBar E).map θ.op x) i j hij).homeomorph (t, v) =
      (t, ((chartBarArrow x (θ.toOrderHom i) (θ.toOrderHom j) 
          (θ.toOrderHom.monotone hij)).homeomorph
        (SimplexCategory.toTop₀.map θ t, v)).2) := rfl

variable {B : TopCat.{u}} {X : Type u} [TopologicalSpace X] {ι : Type u}
  {s : C(B, X)} {π : C(X, B)} (N : Opens X) (c : ι → TopologicalMicrobundleChart E s π)
  (hc : ∀ i, (c i).FillsOverBase N)

/-- Chart changes on the actual entire model fibers give a morphism of simplicial sets.
It respects all simplex operators, including degeneracies, in both simplicial directions. -/
def chartCechBarMap :
    singularCechDiagonal (fun i => (c i).baseSet) ⟶ topBar E where
  app n := ↾(chartCechBarSimplex N c hc n.unop)
  naturality m n θ := by
    ext x
    apply chartBar_ext
    intro i j hij t v
    change (chartBarArrow (chartCechBarSimplex N c hc n.unop
      ((singularCechDiagonal (fun j => (c j).baseSet)).map θ x)) i j hij).homeomorph (t, v) =
      (chartBarArrow ((topBar E).map θ (chartCechBarSimplex N c hc m.unop x)) i j hij).homeomorph
        (t, v)
    refine Eq.trans ?_ (chartBar_map_arrow θ.unop (chartCechBarSimplex N c hc m.unop x)
      i j hij t v).symm
    have h₁ := chartCechBarSimplex_arrow N c hc n.unop
      ((singularCechDiagonal (fun i => (c i).baseSet)).map θ.unop.op x) i j hij t v
    have h₂ := chartCechBarSimplex_arrow N c hc m.unop x (θ.unop.toOrderHom i)
      (θ.unop.toOrderHom j) (θ.unop.toOrderHom.monotone hij) (SimplexCategory.toTop₀.map θ.unop t) v
    refine h₁.trans (Eq.trans ?_ (congrArg
      (fun w : SimplexCategory.toTop₀.obj m.unop × E => (t, w.2)) h₂).symm)
    simp only [singularCechParameter_map]
    let U := fun k => (c k).baseSet
    let z := singularCechParameter U m.unop x (SimplexCategory.toTop₀.map θ.unop t)
    let f : Fin (n.unop.len + 1) → Fin (m.unop.len + 1) := θ.unop.toOrderHom
    have hl (k : Fin (n.unop.len + 1)) := congrArg Sigma.fst (cechNerveMap_component U f k z)
    have hb := cechNerveMap_base U f z
    change (t, ((c (cechNerveComponent U n.unop.len j (cechNerveMap U f z)).1).chart
      ((c (cechNerveComponent U n.unop.len i (cechNerveMap U f z)).1).chart.symm
        (cechNerveBase U n.unop.len (cechNerveMap U f z), v))).2) =
      (t, ((c (cechNerveComponent U m.unop.len (f j) z).1).chart
        ((c (cechNerveComponent U m.unop.len (f i) z).1).chart.symm
          (cechNerveBase U m.unop.len z, v))).2)
    rw [hl i, hl j, hb]

end Smoothability
