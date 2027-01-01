/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.ModTwoCupTables
/-! # The degree-four cup-two square on actual simplicial cochain values. -/
public section

open CategoryTheory
open scoped Simplicial
namespace Smoothability
variable {K : SSet.{0}}
theorem modTwoCochainValues_add_self {n : ℕ} (a : ModTwoCochainValues K n) : a + a = 0 := by
  funext σ
  exact CharTwo.add_self_eq_zero (a σ)
@[expose] def modTwoSquareFourValue (a : ModTwoCochainValues K 4) : ModTwoCochainValues K 6 :=
  modTwoFaceEval cupFace2_4_4 a a
theorem modTwoSquareFourValue_closed (a : ModTwoCochainValues K 4)
    (ha : modTwoValueDifferential a = 0) :
    modTwoValueDifferential (modTwoSquareFourValue a) = 0 := by
  have h := modTwoFaceEval_differential_of_certificate _ _ _ _ _ cupFace2_4_4_boundary a a
  simpa only [modTwoSquareFourValue, ha, modTwoFaceEval_zero_left,
    modTwoFaceEval_zero_right, zero_add, modTwoCochainValues_add_self] using h

theorem modTwoSquareFourValue_add_boundary (a b : ModTwoCochainValues K 4)
    (ha : modTwoValueDifferential a = 0) (hb : modTwoValueDifferential b = 0) :
    modTwoSquareFourValue (a + b) = modTwoSquareFourValue a + modTwoSquareFourValue b +
      modTwoValueDifferential (modTwoFaceEval cupFace3_4_4 a b) := by
  have h := modTwoFaceEval_differential_of_certificate _ _ _ _ _ cupFace3_4_4_boundary a b
  simp only [ha, hb, modTwoFaceEval_zero_left, modTwoFaceEval_zero_right, zero_add] at h
  rw [h, modTwoSquareFourValue, modTwoFaceEval_add_left,
    modTwoFaceEval_add_right, modTwoFaceEval_add_right]
  change _ = modTwoFaceEval cupFace2_4_4 a a + modTwoFaceEval cupFace2_4_4 b b + _
  abel

theorem modTwoSquareFourValue_boundary (c : ModTwoCochainValues K 3) :
    modTwoSquareFourValue (modTwoValueDifferential c) =
      modTwoValueDifferential
        (modTwoFaceEval cupFace2_3_4 c (modTwoValueDifferential c) +
          modTwoFaceEval cupFace1_3_3 c c) := by
  have h₂ := modTwoFaceEval_differential_of_certificate _ _ _ _ _
    cupFace2_3_4_boundary c (modTwoValueDifferential c)
  have h₁ := modTwoFaceEval_differential_of_certificate _ _ _ _ _ cupFace1_3_3_boundary c c
  simp only [modTwoValueDifferential_squared, modTwoFaceEval_zero_right, add_zero] at h₂
  have hs : modTwoFaceEval cupFace0_3_3 c c + modTwoFaceEval cupFace0_3_3 c c = 0 :=
    modTwoCochainValues_add_self _
  rw [add_assoc, hs, add_zero] at h₁
  rw [modTwoValueDifferential_add, h₂, h₁]
  change _ = modTwoSquareFourValue (modTwoValueDifferential c) + _ + _ + (_ + _)
  rw [add_assoc, add_assoc]
  have hc : modTwoFaceEval cupFace1_3_4 c (modTwoValueDifferential c) +
      (modTwoFaceEval cupFace1_4_3 (modTwoValueDifferential c) c +
        (modTwoFaceEval cupFace1_4_3 (modTwoValueDifferential c) c +
          modTwoFaceEval cupFace1_3_4 c (modTwoValueDifferential c))) = 0 := by
    rw [← add_assoc (modTwoFaceEval cupFace1_4_3 _ _), modTwoCochainValues_add_self,
      zero_add, modTwoCochainValues_add_self]
  rw [hc, add_zero]

theorem modTwoSquareFourValue_change (a : ModTwoCochainValues K 4)
    (ha : modTwoValueDifferential a = 0) (c : ModTwoCochainValues K 3) :
    modTwoSquareFourValue (a + modTwoValueDifferential c) =
      modTwoSquareFourValue a + modTwoValueDifferential
        (modTwoFaceEval cupFace2_3_4 c (modTwoValueDifferential c) +
          modTwoFaceEval cupFace1_3_3 c c +
          modTwoFaceEval cupFace3_4_4 a (modTwoValueDifferential c)) := by
  rw [modTwoSquareFourValue_add_boundary a _ ha (modTwoValueDifferential_squared c),
    modTwoSquareFourValue_boundary]
  simp only [modTwoValueDifferential_add, add_assoc]

theorem modTwoSquareFourValue_natural {L : SSet.{0}} (f : K ⟶ L)
    (a : ModTwoCochainValues L 4) (σ : K _⦋6⦌) :
    modTwoSquareFourValue (fun τ => a (f.app _ τ)) σ =
      modTwoSquareFourValue a (f.app _ σ) :=
  modTwoFaceEval_natural f cupFace2_4_4 a a σ
end Smoothability
