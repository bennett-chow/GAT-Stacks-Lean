import Continuation.KirbySiebenmannHomogeneousBar.Comparison
import Continuation.KirbySiebenmannClassifyingPair.Cylinder

/-! Ordinary geometric realization of the three actual homogeneous orbit identifications. -/
noncomputable section
open CategoryTheory
namespace Smoothability.TopologicalHomeomorphismFamily
variable (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Realize the simplicial isomorphism EG/G ≅ BG in the ordinary topology. -/
def realizedFullOrbitHomeomorph (G : SimplicialObject GrpCat.{0}) :
    SSet.toTop.obj (homogeneousFullOrbits G) ≃ₜ SSet.toTop.obj (diagonalBar.obj G) :=
  TopCat.homeoOfIso (SSet.toTop.mapIso (homogeneousOrbitIsoBar G))

/-- Realize EG/PL ≅ the actual TOP-on-cosets diagonal action bar. -/
def realizedPLOrbitActionHomeomorph :
    SSet.toTop.obj (topHomogeneousPLOrbits F) ≃ₜ SSet.toTop.obj (topPLActionBar F) :=
  TopCat.homeoOfIso (SSet.toTop.mapIso (homogeneousPLOrbitIsoActionBar F))

/-- The two original homogeneous orbit maps, realized in their original order. -/
def realizedHomogeneousComparison :
    SSet.toTop.obj (homogeneousFullOrbits (plSimplicial F)) ⟶
      SSet.toTop.obj (homogeneousFullOrbits (simplicial F)) :=
  SSet.toTop.map (homogeneousPLFamilyOrbitInclusion F ≫ homogeneousOrbitForget F)

/-- The realized comparison commutes with the original PL-to-TOP map under the
specified ordinary homeomorphisms on both sides. -/
theorem realizedHomogeneousComparison_square :
    realizedHomogeneousComparison F ≫
      (TopCat.isoOfHomeo (realizedFullOrbitHomeomorph (simplicial F))).hom =
      (TopCat.isoOfHomeo (realizedFullOrbitHomeomorph (plSimplicial F))).hom ≫
        SSet.toTop.map (plBarInclusion F) := by
  let l : homogeneousFullOrbits (plSimplicial F) ⟶ plBar F :=
    (homogeneousOrbitIsoBar (plSimplicial F)).hom
  let r : homogeneousFullOrbits (simplicial F) ⟶ topBar F :=
    (homogeneousOrbitIsoBar (simplicial F)).hom
  let a := homogeneousPLFamilyOrbitInclusion F
  let b := homogeneousOrbitForget F
  let c := (homogeneousPLOrbitIsoActionBar F).hom
  have h₁ : b ≫ r = c ≫ actionBarProjection F := homogeneousOrbitForget_projection F
  have h₂ : a ≫ c = l ≫ plBarToActionBar F := homogeneousPLFamilyOrbitInclusion_square F
  have h : (a ≫ b) ≫ r = l ≫ plBarInclusion F := by
    rw [Category.assoc, h₁, ← Category.assoc, h₂, Category.assoc, plBarToActionBar_projection]
  change SSet.toTop.map (a ≫ b) ≫ SSet.toTop.map r =
    SSet.toTop.map l ≫ SSet.toTop.map (plBarInclusion F)
  rw [← Functor.map_comp, ← Functor.map_comp, h]

/-- The middle homeomorphism identifies the realized forgetful map EG/PL → EG/TOP
with the ordinary realization of the action-bar projection. -/
theorem realizedHomogeneousOrbitForget_square :
    SSet.toTop.map (homogeneousOrbitForget F) ≫
      (TopCat.isoOfHomeo (realizedFullOrbitHomeomorph (simplicial F))).hom =
      (TopCat.isoOfHomeo (realizedPLOrbitActionHomeomorph F)).hom ≫
        SSet.toTop.map (actionBarProjection F) := by
  let r : homogeneousFullOrbits (simplicial F) ⟶ topBar F :=
    (homogeneousOrbitIsoBar (simplicial F)).hom
  let c := (homogeneousPLOrbitIsoActionBar F).hom
  let b := homogeneousOrbitForget F
  have h : b ≫ r = c ≫ actionBarProjection F := homogeneousOrbitForget_projection F
  change SSet.toTop.map b ≫ SSet.toTop.map r =
    SSet.toTop.map c ≫ SSet.toTop.map (actionBarProjection F)
  exact (SSet.toTop.map_comp b r).symm.trans ((congrArg SSet.toTop.map h).trans
    (SSet.toTop.map_comp c (actionBarProjection F)))

end Smoothability.TopologicalHomeomorphismFamily
