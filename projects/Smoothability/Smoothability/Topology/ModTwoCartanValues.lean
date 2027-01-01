/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.ModTwoCartanResidual
public import Smoothability.Topology.ModTwoCupTwoTables
public import Mathlib.Tactic.Ring
/-! # The actual cochain Cartan identity in bidegree two, two. -/
public section
open CategoryTheory
open scoped Simplicial
namespace Smoothability
local notation:arg A "⟦" i "," j "," k "⟧" => A (triangleFace i j k (by decide) (by decide))
variable {K : SSet.{0}}
@[expose] def modTwoCartanTwoTwoPrimitive (a b : ModTwoCochainValues K 2) :
    ModTwoCochainValues K 5 := fun σ =>
  let A (f : SimplexCategory.mk 2 ⟶ SimplexCategory.mk 5) := a (K.map f.op σ)
  let B (f : SimplexCategory.mk 2 ⟶ SimplexCategory.mk 5) := b (K.map f.op σ)
  A⟦0,2,3⟧ * A⟦0,1,2⟧ * B⟦3,4,5⟧ * B⟦2,3,5⟧
theorem modTwoCartanTwoTwo_square_faces (a b : ModTwoCochainValues K 2) (σ : K _⦋6⦌) :
    modTwoSquareFourValue (modTwoFaceEval cupFace0_2_2 a b) σ =
      let A (f : SimplexCategory.mk 2 ⟶ SimplexCategory.mk 6) := a (K.map f.op σ)
      let B (f : SimplexCategory.mk 2 ⟶ SimplexCategory.mk 6) := b (K.map f.op σ)
      A⟦0,1,2⟧ * A⟦2,3,4⟧ * B⟦2,5,6⟧ * B⟦4,5,6⟧ +
      A⟦0,1,2⟧ * A⟦2,3,4⟧ * B⟦2,4,5⟧ * B⟦4,5,6⟧ +
      A⟦0,1,2⟧ * A⟦2,3,4⟧ * B⟦2,3,4⟧ * B⟦4,5,6⟧ +
      A⟦0,1,4⟧ * A⟦1,2,3⟧ * B⟦4,5,6⟧ * B⟦3,4,6⟧ +
      A⟦0,1,3⟧ * A⟦1,2,3⟧ * B⟦3,4,5⟧ * B⟦3,5,6⟧ +
      A⟦0,1,2⟧ * A⟦1,2,4⟧ * B⟦2,3,4⟧ * B⟦4,5,6⟧ +
      A⟦0,3,4⟧ * A⟦0,1,2⟧ * B⟦4,5,6⟧ * B⟦2,3,6⟧ +
      A⟦0,2,3⟧ * A⟦0,1,2⟧ * B⟦3,4,5⟧ * B⟦2,5,6⟧ +
      A⟦0,1,2⟧ * A⟦0,1,4⟧ * B⟦2,3,4⟧ * B⟦4,5,6⟧ := by
  rw [modTwoSquareFourValue, modTwoFaceEval]
  simp only [cupFace2_4_4, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero]
  simp only [cupFace0_2_2_apply, triangleFace_map_comp]
  dsimp [SimplexCategory.mkHom]
  ring
theorem modTwoCartanTwoTwo_first_faces (a b : ModTwoCochainValues K 2) (σ : K _⦋6⦌) :
    modTwoFaceEval cupFace0_4_2 (modTwoFaceEval cupFace0_2_2 a a)
      (modTwoFaceEval cupFace2_2_2 b b) σ =
      let A (f : SimplexCategory.mk 2 ⟶ SimplexCategory.mk 6) := a (K.map f.op σ)
      let B (f : SimplexCategory.mk 2 ⟶ SimplexCategory.mk 6) := b (K.map f.op σ)
      A⟦0,1,2⟧ * A⟦2,3,4⟧ * B⟦4,5,6⟧ * B⟦4,5,6⟧ := by
  rw [modTwoFaceEval]
  simp only [cupFace0_4_2, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero]
  simp only [cupFace0_2_2_apply, cupFace2_2_2_apply, triangleFace_map_comp]
  ac_rfl
theorem modTwoCartanTwoTwo_middle_faces (a b : ModTwoCochainValues K 2) (σ : K _⦋6⦌) :
    modTwoFaceEval cupFace0_3_3 (modTwoFaceEval cupFace1_2_2 a a)
      (modTwoFaceEval cupFace1_2_2 b b) σ =
      let A (f : SimplexCategory.mk 2 ⟶ SimplexCategory.mk 6) := a (K.map f.op σ)
      let B (f : SimplexCategory.mk 2 ⟶ SimplexCategory.mk 6) := b (K.map f.op σ)
      A⟦0,1,3⟧ * A⟦1,2,3⟧ * B⟦3,4,6⟧ * B⟦4,5,6⟧ +
      A⟦0,1,3⟧ * A⟦1,2,3⟧ * B⟦3,5,6⟧ * B⟦3,4,5⟧ +
      A⟦0,2,3⟧ * A⟦0,1,2⟧ * B⟦3,4,6⟧ * B⟦4,5,6⟧ +
      A⟦0,2,3⟧ * A⟦0,1,2⟧ * B⟦3,5,6⟧ * B⟦3,4,5⟧ := by
  rw [modTwoFaceEval]
  simp only [cupFace0_3_3, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero]
  simp only [cupFace1_2_2_apply, triangleFace_map_comp]
  dsimp [SimplexCategory.mkHom]
  ring
theorem modTwoCartanTwoTwo_last_faces (a b : ModTwoCochainValues K 2) (σ : K _⦋6⦌) :
    modTwoFaceEval cupFace0_2_4 (modTwoFaceEval cupFace2_2_2 a a)
      (modTwoFaceEval cupFace0_2_2 b b) σ =
      let A (f : SimplexCategory.mk 2 ⟶ SimplexCategory.mk 6) := a (K.map f.op σ)
      let B (f : SimplexCategory.mk 2 ⟶ SimplexCategory.mk 6) := b (K.map f.op σ)
      A⟦0,1,2⟧ * A⟦0,1,2⟧ * B⟦2,3,4⟧ * B⟦4,5,6⟧ := by
  rw [modTwoFaceEval]
  simp only [cupFace0_2_4, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero]
  simp only [cupFace0_2_2_apply, cupFace2_2_2_apply, triangleFace_map_comp]
  ac_rfl
theorem modTwoCartanTwoTwo_boundary_faces (a b : ModTwoCochainValues K 2) (σ : K _⦋6⦌) :
    modTwoValueDifferential (modTwoCartanTwoTwoPrimitive a b) σ =
      let A (f : SimplexCategory.mk 2 ⟶ SimplexCategory.mk 6) := a (K.map f.op σ)
      let B (f : SimplexCategory.mk 2 ⟶ SimplexCategory.mk 6) := b (K.map f.op σ)
      A⟦1,3,4⟧ * A⟦1,2,3⟧ * B⟦4,5,6⟧ * B⟦3,4,6⟧ +
      A⟦0,3,4⟧ * A⟦0,2,3⟧ * B⟦4,5,6⟧ * B⟦3,4,6⟧ +
      A⟦0,3,4⟧ * A⟦0,1,3⟧ * B⟦4,5,6⟧ * B⟦3,4,6⟧ +
      A⟦0,2,4⟧ * A⟦0,1,2⟧ * B⟦4,5,6⟧ * B⟦2,4,6⟧ +
      A⟦0,2,3⟧ * A⟦0,1,2⟧ * B⟦3,5,6⟧ * B⟦2,3,6⟧ +
      A⟦0,2,3⟧ * A⟦0,1,2⟧ * B⟦3,4,6⟧ * B⟦2,3,6⟧ +
      A⟦0,2,3⟧ * A⟦0,1,2⟧ * B⟦3,4,5⟧ * B⟦2,3,5⟧ := by
  simp only [modTwoValueDifferential, Fin.sum_univ_succ, Finset.univ_unique,
    Fin.default_eq_zero, Finset.sum_singleton, modTwoCartanTwoTwoPrimitive,
    SimplicialObject.δ_def, triangleFace_map_comp]
  norm_num only [SimplexCategory.δ, Fin.succAboveOrderEmb_apply, Fin.succAbove]
  ac_rfl
theorem modTwoCartanTwoTwo_values (a b : ModTwoCochainValues K 2)
    (ha : modTwoValueDifferential a = 0) (hb : modTwoValueDifferential b = 0) :
    modTwoSquareFourValue (modTwoFaceEval cupFace0_2_2 a b) +
      modTwoFaceEval cupFace0_4_2 (modTwoFaceEval cupFace0_2_2 a a)
        (modTwoFaceEval cupFace2_2_2 b b) +
      modTwoFaceEval cupFace0_3_3 (modTwoFaceEval cupFace1_2_2 a a)
        (modTwoFaceEval cupFace1_2_2 b b) +
      modTwoFaceEval cupFace0_2_4 (modTwoFaceEval cupFace2_2_2 a a)
        (modTwoFaceEval cupFace0_2_2 b b) +
      modTwoValueDifferential (modTwoCartanTwoTwoPrimitive a b) = 0 := by
  funext σ
  simp only [Pi.add_apply, Pi.zero_apply, modTwoCartanTwoTwo_square_faces,
    modTwoCartanTwoTwo_first_faces, modTwoCartanTwoTwo_middle_faces,
    modTwoCartanTwoTwo_last_faces, modTwoCartanTwoTwo_boundary_faces]
  simpa only [cartanTwoTwoResidualValues, Pi.zero_apply, add_assoc] using
    congrFun (cartanTwoTwoResidualValues_zero a b ha hb) σ
end Smoothability
