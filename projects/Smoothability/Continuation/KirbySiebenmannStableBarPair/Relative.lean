import Continuation.KirbySiebenmannStableBarPair.Tower
import Continuation.KirbySiebenmannClassifyingPair.Cylinder

/-! The stable relative pair uses the entire geometric realization of the original PL bar. -/
noncomputable section
open CategoryTheory Limits Set TauCeti
namespace Smoothability.TopologicalHomeomorphismFamily
variable (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]
local notation "k" => ZMod 2
local notation "R₂" => ModuleCat.of (ZMod 2) (ZMod 2)

abbrev stableRealizedInclusion := (SSet.toTop.map (stableBarInclusion F)).hom

def stableCylinderPair : TopPair.{0} :=
  TopPair.ofSubset (X := TopCat.of (MappingCylinder (stableRealizedInclusion F)))
    (range (MappingCylinder.incl (stableRealizedInclusion F)))

def stableCylinderProjection : (stableCylinderPair F).fst ⟶ SSet.toTop.obj (stableTopBar F) :=
  TopCat.ofHom (MappingCylinder.proj (stableRealizedInclusion F))

def stableCylinderPLHomeomorph : SSet.toTop.obj (stablePLBar F) ≃ₜ (stableCylinderPair F).snd :=
  MappingCylinder.inclHomeomorph (stableRealizedInclusion F)

theorem stableCylinderPL_projection :
    (TopCat.isoOfHomeo (stableCylinderPLHomeomorph F)).hom ≫ (stableCylinderPair F).map ≫
      stableCylinderProjection F = SSet.toTop.map (stableBarInclusion F) := by
  ext x
  rfl

/-- An ordinary degree-four class on the realized stable TOP bar lifts to the relative
mapping-cylinder group exactly when its genuine stable PL restriction vanishes. -/
theorem stable_relative_lift_iff_restriction_zero
    (b : (SSet.toTop.obj (stableTopBar F)).singularCohomology R₂ k R₂ 4) :
    (∃ a : (stableCylinderPair F).singularCohomology R₂ k R₂ 4,
      (stableCylinderPair F).singularCohomologyπ R₂ k R₂ 4 a =
        TopCat.singularCohomologyMap (stableCylinderProjection F) 4 b) ↔
      TopCat.singularCohomologyMap (SSet.toTop.map (stableBarInclusion F)) 4 b = 0 := by
  let h := TopCat.isoOfHomeo (stableCylinderPLHomeomorph F)
  have he := stableCylinderPL_projection F
  have hi : (stableCylinderPair F).map ≫ stableCylinderProjection F =
      h.inv ≫ SSet.toTop.map (stableBarInclusion F) := by
    rw [← he, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  constructor
  · rintro ⟨a, ha⟩
    rw [← he, TopCat.singularCohomologyMap_comp, ConcreteCategory.comp_apply,
      TopCat.singularCohomologyMap_comp, ConcreteCategory.comp_apply, ← ha,
      relativeCohomology_absolute_restrict_zero, map_zero]
  · intro hz
    apply (ShortComplex.moduleCat_exact_iff _).mp
      ((stableCylinderPair F).singularCohomology_exact_space R₂ k R₂ 4)
    change TopCat.singularCohomologyMap (stableCylinderPair F).map 4
      (TopCat.singularCohomologyMap (stableCylinderProjection F) 4 b) = 0
    rw [← ConcreteCategory.comp_apply, ← TopCat.singularCohomologyMap_comp, hi,
      TopCat.singularCohomologyMap_comp, ConcreteCategory.comp_apply, hz, map_zero]

end Smoothability.TopologicalHomeomorphismFamily
