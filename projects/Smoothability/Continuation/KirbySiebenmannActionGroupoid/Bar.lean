import Continuation.KirbySiebenmannActionGroupoid.Action

/-! Factor the original PL-to-TOP diagonal bar map using the actual coset action groupoids. -/
noncomputable section
open CategoryTheory CategoryTheory.Functor Opposite
namespace Smoothability.TopologicalHomeomorphismFamily

variable (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The diagonal of the nerves of an original simplicial diagram of categories. -/
def diagonalCategoryNerve : SimplicialObject Cat.{0, 0} ⥤ SSet.{0} :=
  (whiskeringRight _ _ _).obj nerveFunctor ⋙ uncurry ⋙
    (whiskeringLeft _ _ _).obj (Functor.diag SimplexCategoryᵒᵖ)

/-- Take the actual degreewise coset action groupoid nerve in the diagonal simplicial degrees. -/
def topPLActionBar : SSet.{0} := diagonalCategoryNerve.obj (topPLActionDiagram F)

/-- The degreewise base-coset equivalence induces this map of the original diagonal bar models. -/
def plBarToActionBar : plBar F ⟶ topPLActionBar F :=
  diagonalCategoryNerve.map (plToActionDiagram F)

/-- Forget the coset while retaining every original TOP label and parameter. -/
def actionBarProjection : topPLActionBar F ⟶ topBar F :=
  diagonalCategoryNerve.map (actionDiagramProjection F)

/-- The factorization recovers exactly the previously constructed diagonal bar inclusion. -/
theorem plBarToActionBar_projection :
    plBarToActionBar F ≫ actionBarProjection F = plBarInclusion F := by
  change diagonalCategoryNerve.map (plToActionDiagram F) ≫
    diagonalCategoryNerve.map (actionDiagramProjection F) = _
  rw [← Functor.map_comp, plToActionDiagram_projection]
  rfl

/-- The functor whose nerve is used in each internal degree of the left-hand map
is an equivalence of categories on the original group and its actual cosets. -/
theorem plToActionDiagram_isEquivalence (n : SimplexCategory) :
    ((plToActionDiagram F).app (op n)).toFunctor.IsEquivalence :=
  cosetStabilizerFunctor_isEquivalence (simplexPLSubgroup F n)

end Smoothability.TopologicalHomeomorphismFamily
