import Continuation.KirbySiebenmannRealizedOrbits.All

/-! A homotopy lift into the realized original homogeneous PL orbit kills the pulled-back class. -/
noncomputable section
open CategoryTheory Smoothability.TopologicalHomeomorphismFamily
local notation "k" => ZMod 2
local notation "R₂" => ModuleCat.of (ZMod 2) (ZMod 2)

example (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] {X : TopCat.{0}}
    (b : (SSet.toTop.obj (topBar F)).singularCohomology R₂ k R₂ 4)
    (a : (cylinderPair F).singularCohomology R₂ k R₂ 4)
    (ha : (cylinderPair F).singularCohomologyπ R₂ k R₂ 4 a =
      TopCat.singularCohomologyMap (cylinderProjection F) 4 b)
    (f : X ⟶ SSet.toTop.obj (homogeneousFullOrbits (simplicial F)))
    (l : X ⟶ SSet.toTop.obj (homogeneousFullOrbits (plSimplicial F)))
    (H : TopCat.Homotopy f (l ≫ realizedHomogeneousComparison F)) :
    TopCat.singularCohomologyMap f 4 (TopCat.singularCohomologyMap
      (TopCat.isoOfHomeo (realizedFullOrbitHomeomorph (simplicial F))).hom 4 b) = 0 := by
  have he := (relative_lift_iff_realizedHomogeneousRestriction_zero F b).mp ⟨a, ha⟩
  rw [H.congr_singularCohomologyMap R₂ k R₂ 4, TopCat.singularCohomologyMap_comp,
    ConcreteCategory.comp_apply, he, map_zero]
