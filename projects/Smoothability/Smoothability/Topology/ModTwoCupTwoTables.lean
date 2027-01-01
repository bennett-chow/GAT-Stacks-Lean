/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.ModTwoCupTables
public import Smoothability.Topology.ModTwoCocycleTriangles
/-! # Degree-two cup tables and the cup-one cocycle identity. -/
public section
open CategoryTheory
open scoped Simplicial
namespace Smoothability
@[expose] def cupFace0_2_2 : List (ModTwoFacePair 2 2 4) :=
  [ (SimplexCategory.mkHom ⟨![0, 1, 2], by decide⟩,
      SimplexCategory.mkHom ⟨![2, 3, 4], by decide⟩)]
@[expose] def cupFace1_2_2 : List (ModTwoFacePair 2 2 3) :=
  [ (SimplexCategory.mkHom ⟨![0, 1, 3], by decide⟩,
      SimplexCategory.mkHom ⟨![1, 2, 3], by decide⟩),
    (SimplexCategory.mkHom ⟨![0, 2, 3], by decide⟩,
      SimplexCategory.mkHom ⟨![0, 1, 2], by decide⟩)]
@[expose] def cupFace2_2_2 : List (ModTwoFacePair 2 2 2) :=
  [ (SimplexCategory.mkHom ⟨![0, 1, 2], by decide⟩,
      SimplexCategory.mkHom ⟨![0, 1, 2], by decide⟩)]
@[expose] def cupFace1_2_3 : List (ModTwoFacePair 2 3 4) :=
  [ (SimplexCategory.mkHom ⟨![0, 1, 4], by decide⟩,
      SimplexCategory.mkHom ⟨![1, 2, 3, 4], by decide⟩),
    (SimplexCategory.mkHom ⟨![0, 3, 4], by decide⟩,
      SimplexCategory.mkHom ⟨![0, 1, 2, 3], by decide⟩)]
@[expose] def cupFace1_3_2 : List (ModTwoFacePair 3 2 4) :=
  [ (SimplexCategory.mkHom ⟨![0, 1, 2, 4], by decide⟩,
      SimplexCategory.mkHom ⟨![2, 3, 4], by decide⟩),
    (SimplexCategory.mkHom ⟨![0, 1, 3, 4], by decide⟩,
      SimplexCategory.mkHom ⟨![1, 2, 3], by decide⟩),
    (SimplexCategory.mkHom ⟨![0, 2, 3, 4], by decide⟩,
      SimplexCategory.mkHom ⟨![0, 1, 2], by decide⟩)]
@[expose] def cupFace0_2_4 : List (ModTwoFacePair 2 4 6) :=
  [ (SimplexCategory.mkHom ⟨![0, 1, 2], by decide⟩,
      SimplexCategory.mkHom ⟨![2, 3, 4, 5, 6], by decide⟩)]
@[expose] def cupFace0_4_2 : List (ModTwoFacePair 4 2 6) :=
  [ (SimplexCategory.mkHom ⟨![0, 1, 2, 3, 4], by decide⟩,
      SimplexCategory.mkHom ⟨![4, 5, 6], by decide⟩)]
theorem cupFace1_2_2_boundary :
    faceParity (modTwoFaceBoundaryOut cupFace1_2_2 ++
      (modTwoFaceBoundaryLeft cupFace1_3_2 ++ modTwoFaceBoundaryRight cupFace1_2_3 ++
        cupFace0_2_2 ++ cupFace0_2_2.map Prod.swap)) = ∅ := by decide +kernel
variable {K : SSet.{0}}
theorem modTwoCupOneTwo_closed (a : ModTwoCochainValues K 2)
    (ha : modTwoValueDifferential a = 0) :
    modTwoValueDifferential (modTwoFaceEval cupFace1_2_2 a a) = 0 := by
  have h := modTwoFaceEval_differential_of_certificate _ _ _ _ _ cupFace1_2_2_boundary a a
  simpa only [ha, modTwoFaceEval_zero_left, modTwoFaceEval_zero_right, zero_add,
    modTwoCochainValues_add_self] using h
theorem cupFace0_2_2_apply (a b : ModTwoCochainValues K 2) (σ : K _⦋4⦌) :
    modTwoFaceEval cupFace0_2_2 a b σ =
      a (K.map (triangleFace 0 1 2 (by decide) (by decide)).op σ) *
        b (K.map (triangleFace 2 3 4 (by decide) (by decide)).op σ) := by
  simp only [modTwoFaceEval, cupFace0_2_2, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero]
  rfl
theorem cupFace1_2_2_apply (a b : ModTwoCochainValues K 2) (σ : K _⦋3⦌) :
    modTwoFaceEval cupFace1_2_2 a b σ =
      a (K.map (triangleFace 0 1 3 (by decide) (by decide)).op σ) *
        b (K.map (triangleFace 1 2 3 (by decide) (by decide)).op σ) +
      a (K.map (triangleFace 0 2 3 (by decide) (by decide)).op σ) *
        b (K.map (triangleFace 0 1 2 (by decide) (by decide)).op σ) := by
  simp only [modTwoFaceEval, cupFace1_2_2, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero]
  rfl
theorem cupFace2_2_2_apply (a b : ModTwoCochainValues K 2) (σ : K _⦋2⦌) :
    modTwoFaceEval cupFace2_2_2 a b σ =
      a (K.map (triangleFace 0 1 2 (by decide) (by decide)).op σ) *
        b (K.map (triangleFace 0 1 2 (by decide) (by decide)).op σ) := by
  simp only [modTwoFaceEval, cupFace2_2_2, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero]
  rfl
end Smoothability
