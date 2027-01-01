import Continuation.KirbySiebenmannVertexIndependence.Prism
import Continuation.KirbySiebenmannSmallClassifier.Transfer
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.HomotopyInvariance

/-! Independence of the chart-label assignment on the original singular cohomology. -/
noncomputable section
open CategoryTheory Set TopologicalSpace Opposite
open scoped Simplicial
namespace Smoothability
open TopologicalHomeomorphismFamily
local notation "F₂" => ZMod 2
local notation "R₂" => ModuleCat.of (ZMod 2) (ZMod 2)

theorem simplexModTwoPullback_comp {S T W : SSet.{0}} (f : S ⟶ T) (g : T ⟶ W) (d : ℕ) :
    simplexModTwoPullback (f ≫ g) d = simplexModTwoPullback g d ≫ simplexModTwoPullback f d := by
  unfold simplexModTwoPullback
  rw [SSet.cochainComplexMap_comp, HomologicalComplex.homologyMap_comp]

theorem simplexModTwoPullback_eq_of_homotopy {S T : SSet.{0}} {f g : S ⟶ T}
    (h : SSet.Homotopy f g) (d : ℕ) : simplexModTwoPullback f d = simplexModTwoPullback g d :=
  ((h.chainComplexMap R₂).linearYonedaFunctorMap F₂ R₂).homologyMap_eq d

/-- On a fixed subordinate cover, changing all vertex chart labels gives exactly
the same pullback on the original singular cohomology of the base. -/
theorem vertexClassifierPullback_change_labels {M : TopCat.{0}} {ι E : Type}
    [NormedAddCommGroup E] (U : ι → Opens M) (V : M → Opens M) (hV : ∀ x, x ∈ V x)
    (a b : M → ι) (ha : ∀ x p, p ∈ V x → (V x : Set M) ⊆ U (a p))
    (hb : ∀ x p, p ∈ V x → (V x : Set M) ⊆ U (b p)) (f : singularCechDiagonal U ⟶ topBar E)
    (d : ℕ) :
    vertexClassifierPullback V hV d (vertexCechMap U V a ha ≫ f) =
      vertexClassifierPullback V hV d (vertexCechMap U V b hb ≫ f) := by
  have h := simplexModTwoPullback_eq_of_homotopy (vertexChoiceHomotopy U V a b ha hb) d
  unfold vertexClassifierPullback
  simp only [Category.assoc, simplexModTwoPullback_comp, h]

end Smoothability
