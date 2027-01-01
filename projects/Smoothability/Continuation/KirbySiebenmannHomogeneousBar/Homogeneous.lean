import Continuation.KirbySiebenmannActionGroupoid.Transport
import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy

/-! Homogeneous simplices of an original simplicial group and their free right action. -/
noncomputable section
open CategoryTheory Opposite
open scoped Simplicial
namespace Smoothability.TopologicalHomeomorphismFamily

universe u
variable (G : SimplicialObject GrpCat.{u})

/-- In degree n the homogeneous simplices are n+1 original elements of G in degree n.
Every parameter operator acts on the elements and on their vertex indices. -/
def homogeneousGroup : SimplicialObject GrpCat.{u} where
  obj n := GrpCat.of (Fin (n.unop.len + 1) → G.obj n)
  map f := GrpCat.ofHom {
    toFun := fun a i => G.map f (a (f.unop.toOrderHom i))
    map_one' := funext fun _ => (G.map f).hom.map_one
    map_mul' a b := funext fun i => (G.map f).hom.map_mul _ _ }
  map_id n := by
    apply GrpCat.ext
    intro a
    funext i
    exact congrArg (fun h : G.obj n ⟶ G.obj n => h (a i)) (G.map_id n)
  map_comp f g := by
    apply GrpCat.ext
    intro a
    funext i
    exact congrArg (fun h : G.obj _ ⟶ G.obj _ => h (a (f.unop.toOrderHom (g.unop.toOrderHom i))))
      (G.map_comp f g)

/-- The underlying homogeneous simplicial set, on the original group coordinates. -/
abbrev homogeneousEG : SSet.{u} := homogeneousGroup G ⋙ forget GrpCat

/-- Diagonal right multiplication in any degree is free on the original tuples. -/
theorem homogeneous_right_free (n : SimplexCategoryᵒᵖ) (a : Fin (n.unop.len + 1) → G.obj n) :
    Function.Injective (fun h : G.obj n => fun i => a i * h) := by
  intro h k e
  exact mul_left_cancel (congrFun e 0)

/-- The free right multiplication commutes with every simplex operator. -/
theorem homogeneous_right_naturality {m n : SimplexCategoryᵒᵖ} (f : m ⟶ n)
    (a : Fin (m.unop.len + 1) → G.obj m) (h : G.obj m) (i : Fin (n.unop.len + 1)) :
    ((homogeneousGroup G).map f (fun j => a j * h)) i =
      ((homogeneousGroup G).map f a) i * G.map f h := (G.map f).hom.map_mul _ _

private def homogeneousOne : (homogeneousEG G) _⦋0⦌ := fun _ => (1 : G.obj (op ⦋0⦌))

/-- An actual simplicial homotopy from the constant identity tuple to the identity map of EG.
The simplex of the interval selects the original element or one separately at each vertex. -/
def homogeneousContraction :
    SSet.Homotopy (SSet.const (homogeneousOne G)) (𝟙 (homogeneousEG G)) where
  h := {
    app n := ↾fun z i => if SSet.stdSimplex.asOrderHom z.2 i = 0 then (1 : G.obj n) else z.1 i
    naturality := by
      intro m n f
      apply ConcreteCategory.hom_ext
      intro z
      funext i
      let j := f.unop.toOrderHom i
      change (if SSet.stdSimplex.asOrderHom z.2 j = 0 then 1 else G.map f (z.1 j)) =
        G.map f (if SSet.stdSimplex.asOrderHom z.2 j = 0 then 1 else z.1 j)
      split
      · exact (G.map f).hom.map_one.symm
      · rfl }
  h₀ := by
    apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    intro a
    funext i
    change (if (0 : Fin 2) = 0 then 1 else a i) =
      G.map (n.unop.const ⦋0⦌ 0).op 1
    exact (G.map (n.unop.const ⦋0⦌ 0).op).hom.map_one.symm
  h₁ := by
    apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    intro a
    funext i
    change (if (1 : Fin 2) = 0 then 1 else a i) = a i
    exact ite_eq_right (by decide)
  rel := by
    apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    intro z
    exact False.elim z.1.2

end Smoothability.TopologicalHomeomorphismFamily
