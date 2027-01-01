import Continuation.KirbySiebenmannStableBarPair.Relative

/-! Restricting stable classes along the actual tower of original finite bar maps. -/
noncomputable section
open CategoryTheory Limits
namespace Smoothability.TopologicalHomeomorphismFamily
variable (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]
local notation "k" => ZMod 2
local notation "R₂" => ModuleCat.of (ZMod 2) (ZMod 2)

/-- Restriction of an ordinary singular class to the chosen finite TOP bar. -/
def stableBarRestriction (n d : ℕ) :
    (SSet.toTop.obj (stableTopBar F)).singularCohomology R₂ k R₂ d ⟶
      (SSet.toTop.obj (topBar (realAxisModel F n))).singularCohomology R₂ k R₂ d :=
  TopCat.singularCohomologyMap (SSet.toTop.map (colimit.ι (topBarTower F) n)) d

private def realizedPullback {X Y : SSet.{0}} (f : X ⟶ Y) (d : ℕ) :
    (SSet.toTop.obj Y).singularCohomology R₂ k R₂ d ⟶
      (SSet.toTop.obj X).singularCohomology R₂ k R₂ d :=
  TopCat.singularCohomologyMap (SSet.toTop.map f) d

private theorem realizedPullback_comp {X Y Z : SSet.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) (d : ℕ) :
    realizedPullback (f ≫ g) d = realizedPullback g d ≫ realizedPullback f d := by
  unfold realizedPullback
  rw [Functor.map_comp, TopCat.singularCohomologyMap_comp]

omit [NormedSpace ℝ F] in
theorem stableBarRestriction_succ (n d : ℕ) :
    stableBarRestriction F (n + 1) d ≫
      TopCat.singularCohomologyMap (SSet.toTop.map (topBarStabilization (realAxisModel F n) ℝ)) d =
        stableBarRestriction F n d := by
  have h := colimit.w (topBarTower F) (homOfLE (n.le_add_right 1))
  rw [topBarTower_succ] at h
  exact (realizedPullback_comp _ _ d).symm.trans
    (congrArg (fun f => realizedPullback f d) h)

/-- The entire PL restriction commutes with passage from the colimit to a finite stage. -/
theorem stableBarRestriction_pl (n d : ℕ) :
    stableBarRestriction F n d ≫
        TopCat.singularCohomologyMap (SSet.toTop.map (plBarInclusion (realAxisModel F n))) d =
      TopCat.singularCohomologyMap (SSet.toTop.map (stableBarInclusion F)) d ≫
        TopCat.singularCohomologyMap (SSet.toTop.map (colimit.ι (plBarTower F) n)) d := by
  have h := congrArg (fun f => realizedPullback f d) (stableBarInclusion_stage F n).symm
  exact (realizedPullback_comp _ _ d).symm.trans (h.trans (realizedPullback_comp _ _ d))

/-- A relative lift of one stable class gives a genuine relative lift at every finite stage. -/
theorem stable_relative_lift_stage (n : ℕ)
    (b : (SSet.toTop.obj (stableTopBar F)).singularCohomology R₂ k R₂ 4)
    (hb : ∃ a : (stableCylinderPair F).singularCohomology R₂ k R₂ 4,
      (stableCylinderPair F).singularCohomologyπ R₂ k R₂ 4 a =
        TopCat.singularCohomologyMap (stableCylinderProjection F) 4 b) :
    ∃ a : (cylinderPair (realAxisModel F n)).singularCohomology R₂ k R₂ 4,
      (cylinderPair (realAxisModel F n)).singularCohomologyπ R₂ k R₂ 4 a =
        TopCat.singularCohomologyMap (cylinderProjection (realAxisModel F n)) 4
          (stableBarRestriction F n 4 b) := by
  apply (relative_lift_iff_restriction_zero _ _).mpr
  have h := ConcreteCategory.congr_hom (stableBarRestriction_pl F n 4) b
  let g := realizedPullback (colimit.ι (plBarTower F) n) 4
  have hz := (stable_relative_lift_iff_restriction_zero F b).mp hb
  exact h.trans ((congrArg (fun x => g x) hz).trans (map_zero g.hom))

end Smoothability.TopologicalHomeomorphismFamily
