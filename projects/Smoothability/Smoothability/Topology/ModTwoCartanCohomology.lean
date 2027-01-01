/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.ModTwoSingularCupCochain
public import Smoothability.Topology.ModTwoCupOneCocycle
public import Smoothability.Topology.ModTwoCartanReduced
public import Smoothability.Topology.ModTwoSquareFour
/-! # The Cartan formula on original singular cohomology in bidegree two, two. -/
public section
open CategoryTheory
noncomputable section
namespace Smoothability
variable (X : Type) [TopologicalSpace X]
local notation "K" => TopCat.toSSet.obj (TopCat.of X)
local notation "C" => modTwoSimplicialCochains K
local notation "V" => modTwoSimplicialCochainValuesEquiv K

theorem singularSqTwoFour_cup_two_two_representatives (a b : (C).cycles 2) :
    singularSqTwoFour X (singularModuleCup (ZMod 2) 2 2 4 rfl
      ((C).homologyπ 2 a) ((C).homologyπ 2 b)) =
    singularModuleCup (ZMod 2) 4 2 6 rfl
      (singularModuleCup (ZMod 2) 2 2 4 rfl ((C).homologyπ 2 a) ((C).homologyπ 2 a))
      ((C).homologyπ 2 b) +
    singularModuleCup (ZMod 2) 3 3 6 rfl
      ((C).homologyπ 3 (modTwoSimplicialCupOneTwoCocycle K a))
      ((C).homologyπ 3 (modTwoSimplicialCupOneTwoCocycle K b)) +
    singularModuleCup (ZMod 2) 2 4 6 rfl ((C).homologyπ 2 a)
      (singularModuleCup (ZMod 2) 2 2 4 rfl ((C).homologyπ 2 b) ((C).homologyπ 2 b)) := by
  have he : (C).homologyπ 6 (modTwoSimplicialSquareCocycle K
      (modTwoSingularCupCocycle X 2 2 4 rfl a b)) =
      (C).homologyπ 6
        (modTwoSingularCupCocycle X 4 2 6 rfl (modTwoSingularCupCocycle X 2 2 4 rfl a a) b +
          modTwoSingularCupCocycle X 3 3 6 rfl (modTwoSimplicialCupOneTwoCocycle K a)
            (modTwoSimplicialCupOneTwoCocycle K b) +
          modTwoSingularCupCocycle X 2 4 6 rfl a (modTwoSingularCupCocycle X 2 2 4 rfl b b)) := by
    apply (C).moduleCat_homologyπ_eq_of_iCycles_sub_eq_d
      ((V 5).symm (modTwoCartanTwoTwoPrimitive (V 2 ((C).iCycles 2 a)) (V 2 ((C).iCycles 2 b))))
    apply (V 6).injective
    simp only [map_sub, map_add, modTwoSimplicialSquareCocycle_iCycles,
      modTwoSimplicialSquareCochain_values, modTwoSingularCupCocycle_iCycles,
      modTwoSingularCupCochain_values_2_2, modTwoSingularCupCochain_values_4_2,
      modTwoSingularCupCochain_values_3_3, modTwoSingularCupCochain_values_2_4,
      modTwoSimplicialCupOneTwoCocycle_values, modTwoSimplicialCochains_d_values,
      LinearEquiv.apply_symm_apply]
    apply sub_eq_iff_eq_add.mpr
    rw [add_comm (modTwoValueDifferential _)]
    exact modTwoCartanTwoTwo_reduced _ _
      (modTwoSimplicialCocycle_values_closed K 2 a) (modTwoSimplicialCocycle_values_closed K 2 b)
  simpa only [map_add, ← singularSqTwoFour_homologyπ,
    modTwoSingularCupCocycle_homologyπ] using he

theorem singularSqTwoFour_cup_two_two
    [Subsingleton (singularModuleCohomology (ZMod 2) 3 X)]
    (a b : singularModuleCohomology (ZMod 2) 2 X) :
    singularSqTwoFour X (singularModuleCup (ZMod 2) 2 2 4 rfl a b) =
      singularModuleCup (ZMod 2) 4 2 6 rfl (singularModuleCup (ZMod 2) 2 2 4 rfl a a) b +
      singularModuleCup (ZMod 2) 2 4 6 rfl a (singularModuleCup (ZMod 2) 2 2 4 rfl b b) := by
  obtain ⟨a, rfl⟩ := (C).moduleCat_homologyπ_surjective 2 a
  obtain ⟨b, rfl⟩ := (C).moduleCat_homologyπ_surjective 2 b
  have hz : (C).homologyπ 3 (modTwoSimplicialCupOneTwoCocycle K a) = 0 :=
    @Subsingleton.elim (singularModuleCohomology (ZMod 2) 3 X) _ _ _
  simpa only [hz, map_zero, LinearMap.zero_apply, add_zero] using
    singularSqTwoFour_cup_two_two_representatives X a b
end Smoothability
