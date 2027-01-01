/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.ModuleCrossProduct
public import Smoothability.Topology.ModuleCohomologyUnit
/-! # External products with the original cohomological unit. -/
public section
noncomputable section
namespace Smoothability
variable (k : Type) [CommRing k] (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y]

theorem singularModuleCross_one_left (n : ℕ) (a : singularModuleCohomology k n Y) :
    singularModuleCross k 0 n n (Nat.zero_add n) (singularModuleOne k X) a =
      singularModuleCohomologyMap k n (ContinuousMap.snd : C(X × Y, Y)) a := by
  rw [singularModuleCross_apply, singularModuleCohomologyMap_one, singularModuleCup_one_left]

theorem singularModuleCross_one_right (n : ℕ) (a : singularModuleCohomology k n X) :
    singularModuleCross k n 0 n (Nat.add_zero n) a (singularModuleOne k Y) =
      singularModuleCohomologyMap k n (ContinuousMap.fst : C(X × Y, X)) a := by
  rw [singularModuleCross_apply, singularModuleCohomologyMap_one, singularModuleCup_one_right]
end Smoothability
