import Continuation.KirbySiebenmannClassifyingPair.Relative
import TauCeti.Topology.Homotopy.MappingCylinder
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-! Relative lifts for the genuine PL inclusion using its closed mapping-cylinder inclusion. -/
noncomputable section
open CategoryTheory Set TauCeti
namespace Smoothability.TopologicalHomeomorphismFamily
variable (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]
local notation "k" => ZMod 2
local notation "R₂" => ModuleCat.of (ZMod 2) (ZMod 2)

abbrev realizedInclusion := (SSet.toTop.map (plBarInclusion F)).hom

def cylinderPair : TopPair.{0} :=
  TopPair.ofSubset (X := TopCat.of (MappingCylinder (realizedInclusion F)))
    (range (MappingCylinder.incl (realizedInclusion F)))

def cylinderProjection : (cylinderPair F).fst ⟶ SSet.toTop.obj (topBar F) :=
  TopCat.ofHom (MappingCylinder.proj (realizedInclusion F))

def cylinderPLHomeomorph : SSet.toTop.obj (plBar F) ≃ₜ (cylinderPair F).snd :=
  MappingCylinder.inclHomeomorph (realizedInclusion F)

theorem cylinderPL_projection :
    (TopCat.isoOfHomeo (cylinderPLHomeomorph F)).hom ≫ (cylinderPair F).map ≫
      cylinderProjection F = SSet.toTop.map (plBarInclusion F) := by
  ext x
  rfl

private theorem cylinder_subspace_projection :
    (cylinderPair F).map ≫ cylinderProjection F =
      (TopCat.isoOfHomeo (cylinderPLHomeomorph F)).inv ≫
        SSet.toTop.map (plBarInclusion F) := by
  ext x
  have h := (cylinderPLHomeomorph F).apply_symm_apply x
  exact congrArg (fun z : (cylinderPair F).snd => cylinderProjection F ((cylinderPair F).map z))
    h.symm

private theorem relative_criterion (P : TopPair.{0}) {X Y : TopCat.{0}}
    (p : P.fst ⟶ Y) (i : X ⟶ Y) (e : X ≅ P.snd)
    (he : e.hom ≫ P.map ≫ p = i) (hi : P.map ≫ p = e.inv ≫ i)
    (b : Y.singularCohomology R₂ k R₂ 4) :
    (∃ a : P.singularCohomology R₂ k R₂ 4,
      P.singularCohomologyπ R₂ k R₂ 4 a = TopCat.singularCohomologyMap p 4 b) ↔
      TopCat.singularCohomologyMap i 4 b = 0 := by
  constructor
  · rintro ⟨a, ha⟩
    rw [← he, TopCat.singularCohomologyMap_comp, ConcreteCategory.comp_apply,
      TopCat.singularCohomologyMap_comp, ConcreteCategory.comp_apply, ← ha,
      relativeCohomology_absolute_restrict_zero, map_zero]
  · intro h
    apply (ShortComplex.moduleCat_exact_iff _).mp (P.singularCohomology_exact_space R₂ k R₂ 4)
    change TopCat.singularCohomologyMap P.map 4 (TopCat.singularCohomologyMap p 4 b) = 0
    rw [← ConcreteCategory.comp_apply, ← TopCat.singularCohomologyMap_comp, hi,
      TopCat.singularCohomologyMap_comp, ConcreteCategory.comp_apply, h, map_zero]

/-- A degree-four singular class on the TOP bar vanishes on the PL bar exactly when its
pullback to the mapping cylinder lifts to cohomology relative to the whole PL bar. -/
theorem relative_lift_iff_restriction_zero
    (b : (SSet.toTop.obj (topBar F)).singularCohomology R₂ k R₂ 4) :
    (∃ a : (cylinderPair F).singularCohomology R₂ k R₂ 4,
      (cylinderPair F).singularCohomologyπ R₂ k R₂ 4 a =
        TopCat.singularCohomologyMap (cylinderProjection F) 4 b) ↔
      TopCat.singularCohomologyMap (SSet.toTop.map (plBarInclusion F)) 4 b = 0 :=
  relative_criterion (cylinderPair F) (cylinderProjection F) (SSet.toTop.map (plBarInclusion F))
    (TopCat.isoOfHomeo (cylinderPLHomeomorph F)) (cylinderPL_projection F)
    (cylinder_subspace_projection F) b

end Smoothability.TopologicalHomeomorphismFamily
