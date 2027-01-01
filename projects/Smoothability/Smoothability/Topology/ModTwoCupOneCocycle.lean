/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.ModTwoSquareFourCochain
public import Smoothability.Topology.ModTwoCupTwoTables
/-! # The original cocycle represented by the cup-one square of a degree-two cocycle. -/
public section
open CategoryTheory
noncomputable section
namespace Smoothability
variable (K : SSet.{0})
local notation "C" => modTwoSimplicialCochains K
local notation "V" => modTwoSimplicialCochainValuesEquiv K

theorem modTwoSimplicialCocycle_values_closed (n : ℕ) (a : (C).cycles n) :
    modTwoValueDifferential (V n ((C).iCycles n a)) = 0 := by
  rw [← modTwoSimplicialCochains_d_values, ← ModuleCat.comp_apply, HomologicalComplex.iCycles_d]
  exact (V (n + 1)).map_zero

@[expose] def modTwoSimplicialCupOneTwoCocycle (a : (C).cycles 2) : (C).cycles 3 :=
  (C).moduleCatCyclesMk
    ((V 3).symm (modTwoFaceEval cupFace1_2_2 (V 2 ((C).iCycles 2 a)) (V 2 ((C).iCycles 2 a))))
    4 (by simp) (by
      apply (V 4).injective
      rw [modTwoSimplicialCochains_d_values, LinearEquiv.apply_symm_apply, map_zero]
      exact modTwoCupOneTwo_closed _ (modTwoSimplicialCocycle_values_closed K 2 a))

theorem modTwoSimplicialCupOneTwoCocycle_values (a : (C).cycles 2) :
    V 3 ((C).iCycles 3 (modTwoSimplicialCupOneTwoCocycle K a)) =
      modTwoFaceEval cupFace1_2_2 (V 2 ((C).iCycles 2 a)) (V 2 ((C).iCycles 2 a)) := by
  rw [modTwoSimplicialCupOneTwoCocycle, HomologicalComplex.iCycles_moduleCatCyclesMk,
    LinearEquiv.apply_symm_apply]
end Smoothability
