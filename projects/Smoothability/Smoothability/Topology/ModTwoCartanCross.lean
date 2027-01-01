/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.ModTwoCartanCohomology
public import Smoothability.Topology.FourManifoldProductThree
public import Smoothability.Topology.ModuleCrossProduct
/-! # The original degree-two external-product Cartan formula for closed four-manifolds. -/
public section
open IndexTheory.Donaldson
namespace Smoothability
variable (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y]
  [T2Space X] [CompactSpace X] [ChartedSpace Model4 X] [SimplyConnectedSpace X]
  [T2Space Y] [CompactSpace Y] [ChartedSpace Model4 Y] [SimplyConnectedSpace Y]
theorem singularSqTwoFour_cross_two_two
    (a : singularModuleCohomology (ZMod 2) 2 X)
    (b : singularModuleCohomology (ZMod 2) 2 Y) :
    singularSqTwoFour (X × Y) (singularModuleCross (ZMod 2) 2 2 4 rfl a b) =
      singularModuleCross (ZMod 2) 4 2 6 rfl (singularModuleCup (ZMod 2) 2 2 4 rfl a a) b +
      singularModuleCross (ZMod 2) 2 4 6 rfl a (singularModuleCup (ZMod 2) 2 2 4 rfl b b) := by
  let :=  subsingleton_singularModuleCohomology_prod_three_of_fourManifolds (ZMod 2) X Y
  simp only [singularModuleCross_apply, singularModuleCohomologyMap_cup,
    singularSqTwoFour_cup_two_two]
end Smoothability
