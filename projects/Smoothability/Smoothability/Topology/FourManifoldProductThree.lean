/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.FourManifoldProductCohomology
/-! # Original third cohomology of products of simply connected closed four-manifolds. -/
public section
open CategoryTheory Limits IndexTheory.Donaldson
open scoped TensorProduct
noncomputable section
namespace Smoothability
variable (k : Type) [Field k]
variable (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y]
  [T2Space X] [CompactSpace X] [ChartedSpace Model4 X] [SimplyConnectedSpace X]
  [T2Space Y] [CompactSpace Y] [ChartedSpace Model4 Y] [SimplyConnectedSpace Y]
theorem subsingleton_singularModuleCohomology_prod_three_of_fourManifolds :
    Subsingleton (singularModuleCohomology k 3 (X × Y)) := by
  have : Subsingleton (singularModuleHomology k 1 X) := ModuleCat.subsingleton_of_isZero
    (isZero_singularModuleHomology_one_of_simplyConnected k X)
  have : Subsingleton (singularModuleHomology k 3 X) := ModuleCat.subsingleton_of_isZero
    (isZero_singularModuleHomology_three_of_fourManifold k X)
  have : Subsingleton (singularModuleHomology k 1 Y) := ModuleCat.subsingleton_of_isZero
    (isZero_singularModuleHomology_one_of_simplyConnected k Y)
  have : Subsingleton (singularModuleHomology k 3 Y) := ModuleCat.subsingleton_of_isZero
    (isZero_singularModuleHomology_three_of_fourManifold k Y)
  refine ⟨fun a b => ?_⟩
  apply singularModuleCohomology_prod_ext k 3 a b
  intro p q hpq c d
  have hp : p ≤ 3 := by omega
  interval_cases p
  · have hq : q = 3 := by omega
    subst q
    have hd : d = 0 := Subsingleton.elim _ _
    rw [hd, TensorProduct.tmul_zero, map_zero, map_zero, map_zero]
  · have hc : c = 0 := Subsingleton.elim _ _
    rw [hc, TensorProduct.zero_tmul, map_zero, map_zero, map_zero]
  · have hq : q = 1 := by omega
    subst q
    have hd : d = 0 := Subsingleton.elim _ _
    rw [hd, TensorProduct.tmul_zero, map_zero, map_zero, map_zero]
  · have hc : c = 0 := Subsingleton.elim _ _
    rw [hc, TensorProduct.zero_tmul, map_zero, map_zero, map_zero]
end Smoothability
