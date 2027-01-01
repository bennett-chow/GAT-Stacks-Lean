import Continuation.KirbySiebenmannCechBar.Map
import Smoothability.Topology.CechCoveredNerve

/-! The genuine morphism of singular Čech diagonals induced by a cover refinement. -/
noncomputable section
open CategoryTheory CategoryTheory.Functor Opposite TopologicalSpace Set
open scoped Simplicial
namespace Smoothability
universe u
variable {B : TopCat.{u}} {κ ι : Type u}
variable (W : κ → Opens B) (U : ι → Opens B) (r : κ → ι) (h : ∀ i, W i ≤ U (r i))

/-- Apply the original map of cover arrows over the identity, then the singular simplex
functor levelwise, and take the same diagonal in both directions. -/
def singularCechRefinement : singularCechDiagonal W ⟶ singularCechDiagonal U :=
  whiskerLeft (Functor.diag SimplexCategoryᵒᵖ)
    (uncurry.map (whiskerRight (Arrow.mapCechNerve
      (cechCoveredArrowMap W U (𝟙 B) r (fun i _ hx => h i hx))) TopCat.toSSet))

theorem singularCechRefinement_eval (n : SimplexCategory) (x : (singularCechDiagonal W).obj (op n))
    (t : SimplexCategory.toTop₀.obj n) :
    singularCechParameter U n ((singularCechRefinement W U r h).app (op n) x) t =
      cechCoveredNerveMap W U (𝟙 B) r (fun i _ hx => h i hx) n.len
        (singularCechParameter W n x t) :=
  rfl

theorem singularCechRefinement_base (n : SimplexCategory) (x : (singularCechDiagonal W).obj (op n))
    (t : SimplexCategory.toTop₀.obj n) :
    cechNerveBase U n.len
        (singularCechParameter U n ((singularCechRefinement W U r h).app (op n) x) t) =
      cechNerveBase W n.len (singularCechParameter W n x t) := by
  rw [singularCechRefinement_eval]
  exact cechCoveredNerveMap_base W U (𝟙 B) r _ n.len _

theorem singularCechRefinement_index (n : SimplexCategory)
    (x : (singularCechDiagonal W).obj (op n))
    (k : Fin (n.len + 1)) (t : SimplexCategory.toTop₀.obj n) :
    (cechNerveComponent U n.len k
      (singularCechParameter U n ((singularCechRefinement W U r h).app (op n) x) t)).1 =
        r (cechNerveComponent W n.len k (singularCechParameter W n x t)).1 := by
  rw [singularCechRefinement_eval]
  exact cechCoveredNerveMap_index W U (𝟙 B) r _ n.len k _

end Smoothability
