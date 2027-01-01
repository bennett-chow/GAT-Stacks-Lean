import Continuation.KirbySiebenmannAtlasHomotopy.Mixed
import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy

/-! Simplicial homotopy between two actual refinement morphisms over the identity base map. -/
noncomputable section
open CategoryTheory Opposite TopologicalSpace Set
open scoped Simplicial
namespace Smoothability
universe u
variable {B : TopCat.{u}} {κ ι : Type u}
variable (W : κ → Opens B) (U : ι → Opens B) (r : Fin 2 → κ → ι) (h : ∀ b i, W i ≤ U (r b i))

private def mixedRefinementSimplex (n : SimplexCategory) (x : (singularCechDiagonal W).obj (op n))
    (z : (Δ[1] : SSet.{u}).obj (op n)) : (singularCechDiagonal U).obj (op n) :=
  let l := SSet.stdSimplex.asOrderHom z
  ((CechNerveSpace U n.len).toSSetObjEquiv (op n)).symm
    ((cechMixedNerveMap W U n.len (fun i => r (l i)) (fun i => h (l i))).hom.comp
      (singularCechParameter W n x))

private theorem mixed_eval (n : SimplexCategory) (x : (singularCechDiagonal W).obj (op n))
    (z : (Δ[1] : SSet.{u}).obj (op n)) (t : SimplexCategory.toTop₀.obj n) :
    singularCechParameter U n (mixedRefinementSimplex W U r h n x z) t =
      cechMixedNerveMap W U n.len (fun i => r (SSet.stdSimplex.asOrderHom z i))
        (fun i => h (SSet.stdSimplex.asOrderHom z i)) (singularCechParameter W n x t) := by
  exact DFunLike.congr_fun (((CechNerveSpace U n.len).toSSetObjEquiv (op n)).apply_symm_apply _) t

private theorem mixed_base (n : SimplexCategory) (x : (singularCechDiagonal W).obj (op n))
    (z : (Δ[1] : SSet.{u}).obj (op n)) (t : SimplexCategory.toTop₀.obj n) :
    cechNerveBase U n.len (singularCechParameter U n (mixedRefinementSimplex W U r h n x z) t) =
      cechNerveBase W n.len (singularCechParameter W n x t) := by
  rw [mixed_eval, cechMixedNerveMap_base]

private theorem mixed_index (n : SimplexCategory) (x : (singularCechDiagonal W).obj (op n))
    (z : (Δ[1] : SSet.{u}).obj (op n)) (t : SimplexCategory.toTop₀.obj n) (i : Fin (n.len + 1)) :
    (cechNerveComponent U n.len i
      (singularCechParameter U n (mixedRefinementSimplex W U r h n x z) t)).1 =
        r (SSet.stdSimplex.asOrderHom z i) (cechNerveComponent W n.len i
          (singularCechParameter W n x t)).1 := by
  rw [mixed_eval, cechMixedNerveMap_index]

private theorem singularCech_ext (n : SimplexCategory) {x y : (singularCechDiagonal U).obj (op n)}
    (hb : ∀ t, cechNerveBase U n.len (singularCechParameter U n x t) =
      cechNerveBase U n.len (singularCechParameter U n y t))
    (hi : ∀ t i, (cechNerveComponent U n.len i (singularCechParameter U n x t)).1 =
      (cechNerveComponent U n.len i (singularCechParameter U n y t)).1) : x = y := by
  apply ((CechNerveSpace U n.len).toSSetObjEquiv (op n)).injective
  exact ContinuousMap.ext (fun t => cechNervePoint_ext_base_indices U _ (hb t) (hi t))

private theorem map_base (V : ι → Opens B) {m n : SimplexCategoryᵒᵖ} (θ : m ⟶ n)
    (x : (singularCechDiagonal V).obj m) (t : SimplexCategory.toTop₀.obj n.unop) :
    cechNerveBase V n.unop.len
      (singularCechParameter V n.unop ((singularCechDiagonal V).map θ x) t) =
      cechNerveBase V m.unop.len
        (singularCechParameter V m.unop x (SimplexCategory.toTop₀.map θ.unop t)) := by
  exact cechNerveMap_base V θ.unop.toOrderHom _

private theorem map_index (V : ι → Opens B) {m n : SimplexCategoryᵒᵖ} (θ : m ⟶ n)
    (x : (singularCechDiagonal V).obj m) (t : SimplexCategory.toTop₀.obj n.unop)
    (i : Fin (n.unop.len + 1)) :
    (cechNerveComponent V n.unop.len i
      (singularCechParameter V n.unop ((singularCechDiagonal V).map θ x) t)).1 =
    (cechNerveComponent V m.unop.len (θ.unop.toOrderHom i)
      (singularCechParameter V m.unop x (SimplexCategory.toTop₀.map θ.unop t))).1 := by
  exact congrArg Sigma.fst (cechNerveMap_component V θ.unop.toOrderHom i _)

/-- The two refinement functions induce homotopic maps of the actual singular Čech diagonals.
The simplex of time assigns a branch to each chart slot while leaving the base parameter fixed. -/
def singularCechRefinementHomotopy :
    SSet.Homotopy (singularCechRefinement W U (r 0) (h 0))
      (singularCechRefinement W U (r 1) (h 1)) where
  h :=
    { app := fun n => ↾fun z => mixedRefinementSimplex W U r h n.unop z.1 z.2
      naturality := by
        intro m n θ
        apply ConcreteCategory.hom_ext
        intro z
        change mixedRefinementSimplex W U r h n.unop ((singularCechDiagonal W).map θ z.1)
          ((Δ[1] : SSet.{u}).map θ z.2) =
            (singularCechDiagonal U).map θ (mixedRefinementSimplex W U r h m.unop z.1 z.2)
        apply singularCech_ext U n.unop
        · intro t
          exact (mixed_base W U r h _ _ _ _).trans
            ((map_base W θ z.1 t).trans ((map_base U θ _ t).trans
              (mixed_base W U r h _ _ _ _)).symm)
        · intro t i
          refine (mixed_index W U r h _ _ _ _ i).trans ?_
          refine Eq.trans ?_ ((map_index U θ _ t i).trans
            (mixed_index W U r h _ _ _ _ _)).symm
          exact congrArg (r (SSet.stdSimplex.asOrderHom z.2 (θ.unop.toOrderHom i)))
            (map_index W θ z.1 t i) }
  h₀ := by
    apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    intro x
    apply singularCech_ext U n.unop
    · intro t
      change cechNerveBase U _
        (singularCechParameter U _ (mixedRefinementSimplex W U r h _ x _) t) =
        cechNerveBase U _ (singularCechParameter U _
          ((singularCechRefinement W U (r 0) (h 0)).app n x) t)
      rw [mixed_base, singularCechRefinement_base]
    · intro t i
      change (cechNerveComponent U _ i (singularCechParameter U _
        (mixedRefinementSimplex W U r h _ x _) t)).1 = (cechNerveComponent U _ i
          (singularCechParameter U _ ((singularCechRefinement W U (r 0) (h 0)).app n x) t)).1
      rw [mixed_index, singularCechRefinement_index]
      rfl
  h₁ := by
    apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    intro x
    apply singularCech_ext U n.unop
    · intro t
      change cechNerveBase U _
        (singularCechParameter U _ (mixedRefinementSimplex W U r h _ x _) t) =
        cechNerveBase U _ (singularCechParameter U _
          ((singularCechRefinement W U (r 1) (h 1)).app n x) t)
      rw [mixed_base, singularCechRefinement_base]
    · intro t i
      change (cechNerveComponent U _ i (singularCechParameter U _
        (mixedRefinementSimplex W U r h _ x _) t)).1 = (cechNerveComponent U _ i
          (singularCechParameter U _ ((singularCechRefinement W U (r 1) (h 1)).app n x) t)).1
      rw [mixed_index, singularCechRefinement_index]
      rfl
  rel := by
    apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    intro z
    exact False.elim z.1.2

end Smoothability
