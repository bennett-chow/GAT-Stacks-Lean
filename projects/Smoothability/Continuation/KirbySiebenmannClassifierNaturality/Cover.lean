import Continuation.KirbySiebenmannVertexIndependence.Canonical
import Smoothability.Topology.CechCoveredNerve

/-! Actual maps of covered spaces on vertex lifts of the original singular simplices. -/
noncomputable section
open CategoryTheory CategoryTheory.Functor Opposite TopologicalSpace Set
open scoped Simplicial
namespace Smoothability
variable {A B : TopCat.{0}} {ι κ : Type} (g : A ⟶ B)

def classifierPreimageOpen (U : Opens B) : Opens A :=
  ⟨g ⁻¹' U, U.isOpen.preimage g.hom.continuous⟩

/-- Apply the map of cover arrows to the true singular Čech diagonal. -/
def singularCechCoveredMap (W : κ → Opens A) (U : ι → Opens B) (r : κ → ι)
    (hr : ∀ i, MapsTo g (W i) (U (r i))) : singularCechDiagonal W ⟶ singularCechDiagonal U :=
  whiskerLeft (Functor.diag SimplexCategoryᵒᵖ)
    (uncurry.map (whiskerRight (Arrow.mapCechNerve (cechCoveredArrowMap W U g r hr)) TopCat.toSSet))

theorem singularCechCoveredMap_eval (W : κ → Opens A) (U : ι → Opens B) (r : κ → ι)
    (hr : ∀ i, MapsTo g (W i) (U (r i))) (n : SimplexCategory)
    (x : (singularCechDiagonal W).obj (op n)) (t : SimplexCategory.toTop₀.obj n) :
    singularCechParameter U n ((singularCechCoveredMap g W U r hr).app (op n) x) t =
      cechCoveredNerveMap W U g r hr n.len (singularCechParameter W n x t) := rfl

/-- The simplicial map on the original subordinate simplices applies g to their values. -/
def vertexSmallCoveredMap (V : B → Opens B) :
    vertexSmallSingularSet (fun x => classifierPreimageOpen g (V (g x))) ⟶
      vertexSmallSingularSet V :=
  A.smallSingularSubcomplexMap _ _ g (fun x => g x) (fun _ _ hx => hx)

theorem vertexSmallCoveredMap_comp (V : B → Opens B) :
    vertexSmallCoveredMap g V ≫ (B.smallSingularSubcomplex (fun x => (V x : Set B))).ι =
      (A.smallSingularSubcomplex (fun x => (classifierPreimageOpen g (V (g x)) : Set A))).ι ≫
        TopCat.toSSet.map g := rfl

end Smoothability
