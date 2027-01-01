import Continuation.KirbySiebenmannRealizedOrbits.Realization

/-! The mod-two degree-four restriction criterion on ordinary realized orbit spaces. -/
noncomputable section
open CategoryTheory
namespace Smoothability.TopologicalHomeomorphismFamily
variable (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]
local notation "k" => ZMod 2
local notation "R₂" => ModuleCat.of (ZMod 2) (ZMod 2)

private theorem iso_pullback_zero {A B : TopCat.{0}} (l : A ≅ B)
    (b : B.singularCohomology R₂ k R₂ 4) :
    TopCat.singularCohomologyMap l.hom 4 b = 0 ↔ b = 0 := by
  constructor
  · intro hb
    have h := congrArg (fun f : B ⟶ B => TopCat.singularCohomologyMap f 4 b) l.inv_hom_id
    rw [TopCat.singularCohomologyMap_comp, ConcreteCategory.comp_apply, hb, map_zero,
      TopCat.singularCohomologyMap_id] at h
    exact h.symm
  · intro hb
    rw [hb, map_zero]

/-- The original degree-four class has a relative lift on the original mapping-cylinder
pair precisely when its pullback on the actual realized homogeneous EH/H → EG/G map is zero. -/
theorem relative_lift_iff_realizedHomogeneousRestriction_zero
    (b : (SSet.toTop.obj (topBar F)).singularCohomology R₂ k R₂ 4) :
    (∃ a : (cylinderPair F).singularCohomology R₂ k R₂ 4,
      (cylinderPair F).singularCohomologyπ R₂ k R₂ 4 a =
        TopCat.singularCohomologyMap (cylinderProjection F) 4 b) ↔
      TopCat.singularCohomologyMap (realizedHomogeneousComparison F) 4
        (TopCat.singularCohomologyMap
          (TopCat.isoOfHomeo (realizedFullOrbitHomeomorph (simplicial F))).hom 4 b) = 0 := by
  refine (relative_lift_iff_restriction_zero F b).trans ?_
  let l : SSet.toTop.obj (homogeneousFullOrbits (plSimplicial F)) ≅ SSet.toTop.obj (plBar F) :=
    TopCat.isoOfHomeo (realizedFullOrbitHomeomorph (plSimplicial F))
  let r : SSet.toTop.obj (homogeneousFullOrbits (simplicial F)) ≅ SSet.toTop.obj (topBar F) :=
    TopCat.isoOfHomeo (realizedFullOrbitHomeomorph (simplicial F))
  let i := SSet.toTop.map (plBarInclusion F)
  have hs : realizedHomogeneousComparison F ≫ r.hom = l.hom ≫ i :=
    realizedHomogeneousComparison_square F
  have h := congrArg (fun f : SSet.toTop.obj (homogeneousFullOrbits (plSimplicial F)) ⟶
    SSet.toTop.obj (topBar F) => TopCat.singularCohomologyMap f 4 b) hs
  simp only [TopCat.singularCohomologyMap_comp, ConcreteCategory.comp_apply] at h
  refine (iso_pullback_zero l (TopCat.singularCohomologyMap i 4 b)).symm.trans ?_
  exact ⟨fun hz => h.trans hz, fun hz => h.symm.trans hz⟩

end Smoothability.TopologicalHomeomorphismFamily
