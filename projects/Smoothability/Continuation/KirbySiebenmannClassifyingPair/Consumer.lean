import Continuation.KirbySiebenmannClassifyingPair.All

/-! A relative lift forces zero on any manifold classifying map homotopic to a PL lift. -/
noncomputable section
open CategoryTheory Smoothability.TopologicalHomeomorphismFamily
local notation "k" => ZMod 2
local notation "R₂" => ModuleCat.of (ZMod 2) (ZMod 2)
example {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {X : TopCat.{0}}
    (b : (SSet.toTop.obj (topBar F)).singularCohomology R₂ k R₂ 4)
    (a : (cylinderPair F).singularCohomology R₂ k R₂ 4)
    (ha : (cylinderPair F).singularCohomologyπ R₂ k R₂ 4 a =
      TopCat.singularCohomologyMap (cylinderProjection F) 4 b)
    (g : X ⟶ SSet.toTop.obj (topBar F)) (l : X ⟶ SSet.toTop.obj (plBar F))
    (H : TopCat.Homotopy g (l ≫ SSet.toTop.map (plBarInclusion F))) :
    TopCat.singularCohomologyMap g 4 b = 0 := by
  have h := (relative_lift_iff_restriction_zero F b).mp ⟨a, ha⟩
  rw [H.congr_singularCohomologyMap R₂ k R₂ 4, TopCat.singularCohomologyMap_comp,
    ConcreteCategory.comp_apply, h, map_zero]
