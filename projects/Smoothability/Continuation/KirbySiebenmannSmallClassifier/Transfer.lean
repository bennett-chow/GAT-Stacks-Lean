import Continuation.KirbySiebenmannSmallClassifier.Simplicial
import Continuation.KirbySiebenmannClassifyingPair.Cylinder
import TauCeti.AlgebraicTopology.Singular.Subdivision.Small.Equiv

/-! Transfer to the original singular cohomology through the actual small-chain inclusion. -/
noncomputable section
open CategoryTheory Set TopologicalSpace Opposite
open scoped Simplicial
namespace Smoothability
open TopologicalHomeomorphismFamily
local notation "F₂" => ZMod 2
local notation "R₂" => ModuleCat.of (ZMod 2) (ZMod 2)

abbrev simplexModTwoCohomology (S : SSet.{0}) (d : ℕ) : ModuleCat (ZMod 2) :=
  ((S.chainComplex R₂).linearYonedaObj F₂ R₂).homology d

def simplexModTwoPullback {S T : SSet.{0}} (f : S ⟶ T) (d : ℕ) :
    simplexModTwoCohomology T d ⟶ simplexModTwoCohomology S d :=
  HomologicalComplex.homologyMap (SSet.cochainComplexMap (R := R₂) (k := F₂) (M := R₂) f) d

variable {M : TopCat.{0}} (V : M → Opens M) (hV : ∀ x, x ∈ V x)

include hV in
private theorem vertexCover_iUnion : (⋃ x : M, (V x : Set M)) = univ := by
  apply eq_univ_of_forall
  exact fun x => mem_iUnion_of_mem x (hV x)

/-- Restriction of original singular cohomology to the simplices small for the
chosen open cover is an isomorphism in every degree. -/
def vertexSmallRestrictionIso (d : ℕ) :
    M.singularCohomology R₂ F₂ R₂ d ≅ simplexModTwoCohomology (vertexSmallSingularSet V) d :=
  ((TauCeti.smallSingularChainHomotopyEquiv R₂ (fun x => (V x : Set M))
    (fun x => (V x).isOpen) (vertexCover_iUnion V hV)).linearYonedaFunctorMap F₂ R₂).toHomologyIso d

theorem vertexSmallRestrictionIso_hom (d : ℕ) :
    (vertexSmallRestrictionIso V hV d).hom =
      simplexModTwoPullback (M.smallSingularSubcomplex (fun x => (V x : Set M))).ι d := rfl

/-- Pull a class on the realized TOP bar to the original cohomology of the base.
The unit of realization/singular and the inverse small-chain restriction keep both
the ordinary singular cochains on the base and the original bar representation. -/
def vertexClassifierPullback {E : Type} [NormedAddCommGroup E] (d : ℕ)
    (f : vertexSmallSingularSet V ⟶ topBar E) :
    (SSet.toTop.obj (topBar E)).singularCohomology R₂ F₂ R₂ d ⟶ M.singularCohomology R₂ F₂ R₂ d :=
  simplexModTwoPullback (f ≫ sSetTopAdj.unit.app (topBar E)) d ≫
    (vertexSmallRestrictionIso V hV d).inv

theorem vertexClassifierPullback_restrict {E : Type} [NormedAddCommGroup E] (d : ℕ)
    (f : vertexSmallSingularSet V ⟶ topBar E) :
    vertexClassifierPullback V hV d f ≫
      simplexModTwoPullback (M.smallSingularSubcomplex (fun x => (V x : Set M))).ι d =
        simplexModTwoPullback (f ≫ sSetTopAdj.unit.app (topBar E)) d := by
  rw [← vertexSmallRestrictionIso_hom V hV, vertexClassifierPullback, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

end Smoothability
