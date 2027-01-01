/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.ModTwoCartanValues
/-! # The square-zero and reduced Cartan cochain identities. -/
public section
open CategoryTheory
open scoped Simplicial
namespace Smoothability
variable {K : SSet.{0}}
theorem modTwo_mul_self (x : ZMod 2) : x * x = x := by
  fin_cases x <;> rfl

theorem modTwoCupTwoTwo_self (a : ModTwoCochainValues K 2) :
    modTwoFaceEval cupFace2_2_2 a a = a := by
  funext σ
  rw [cupFace2_2_2_apply]
  have hi : triangleFace (0 : Fin 3) 1 2 (by decide) (by decide) =
      𝟙 (SimplexCategory.mk 2) := by decide
  rw [hi, op_id, Functor.map_id_apply, modTwo_mul_self]

theorem modTwoCartanTwoTwo_reduced (a b : ModTwoCochainValues K 2)
    (ha : modTwoValueDifferential a = 0) (hb : modTwoValueDifferential b = 0) :
    modTwoSquareFourValue (modTwoFaceEval cupFace0_2_2 a b) =
      modTwoFaceEval cupFace0_4_2 (modTwoFaceEval cupFace0_2_2 a a) b +
      modTwoFaceEval cupFace0_3_3 (modTwoFaceEval cupFace1_2_2 a a)
        (modTwoFaceEval cupFace1_2_2 b b) +
      modTwoFaceEval cupFace0_2_4 a (modTwoFaceEval cupFace0_2_2 b b) +
      modTwoValueDifferential (modTwoCartanTwoTwoPrimitive a b) := by
  have h := modTwoCartanTwoTwo_values a b ha hb
  rw [modTwoCupTwoTwo_self, modTwoCupTwoTwo_self] at h
  funext σ
  have hσ := congrFun h σ
  simp only [Pi.add_apply, Pi.zero_apply, add_assoc] at hσ
  simpa only [Pi.add_apply, add_assoc] using
    (eq_neg_of_add_eq_zero_left hσ).trans (CharTwo.neg_eq _)
end Smoothability
