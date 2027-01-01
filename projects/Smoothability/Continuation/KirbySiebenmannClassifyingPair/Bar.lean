import Continuation.KirbySiebenmannSimplicialPL.Stabilization
import Mathlib.CategoryTheory.SingleObj
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.CategoryTheory.Functor.Currying

/-! The diagonal of the degreewise group nerve for the actual simplicial TOP and PL families. -/
noncomputable section
open CategoryTheory CategoryTheory.Functor Opposite
open scoped Simplicial
namespace Smoothability.TopologicalHomeomorphismFamily
universe u

/-- In each degree take the nerve of the one-object category of the original group. -/
def groupNerve : GrpCat.{u} ⥤ SSet.{u} :=
  forget₂ GrpCat MonCat ⋙ MonCat.toCat ⋙ nerveFunctor

/-- Both simplicial directions vary. An n-simplex is a composable string of n arrows
from the degree-n group, retaining all of its original simplex parameters. -/
def diagonalBar : SimplicialObject GrpCat.{u} ⥤ SSet.{u} :=
  (whiskeringRight _ _ _).obj groupNerve ⋙ uncurry ⋙
    (whiskeringLeft _ _ _).obj (Functor.diag SimplexCategoryᵒᵖ)

variable (F : Type u) [NormedAddCommGroup F] [NormedSpace ℝ F]

def topBar : SSet.{u} := diagonalBar.obj (simplicial F)

def plBar : SSet.{u} := diagonalBar.obj (plSimplicial F)

/-- Degree-by-degree the map is the nerve of the literal inclusion of PL families. -/
def plBarInclusion : plBar F ⟶ topBar F := diagonalBar.map (plSimplicialInclusion F)

theorem diagonalBar_vertex_unique (G : SimplicialObject GrpCat.{u}) :
    Subsingleton ((diagonalBar.obj G).obj (op ⦋0⦌)) := by
  change Subsingleton (ComposableArrows (SingleObj (G.obj (op ⦋0⦌))) 0)
  exact nerveEquiv.injective.subsingleton

end Smoothability.TopologicalHomeomorphismFamily
