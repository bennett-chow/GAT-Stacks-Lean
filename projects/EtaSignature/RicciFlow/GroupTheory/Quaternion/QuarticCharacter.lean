/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.GroupTheory.Quaternion.Parity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # The quartic character of an odd generalized quaternion group -/

namespace QuaternionGroup

private def doubleResidue : ZMod 2 →+ ZMod 4 where
  toFun a := 2 * (a.val : ZMod 4)
  map_zero' := rfl
  map_add' a b := by fin_cases a <;> fin_cases b <;> decide

private def rotationResidue (n : ℕ) : ZMod (2 * n) →+ ZMod 4 :=
  doubleResidue.comp (ZMod.castHom (dvd_mul_right 2 n) (ZMod 2)).toAddMonoidHom

private theorem rotationResidue_add_self (n : ℕ) (a : ZMod (2 * n)) :
    rotationResidue n a + rotationResidue n a = 0 := by
  change doubleResidue _ + doubleResidue _ = 0
  generalize (ZMod.castHom (dvd_mul_right 2 n) (ZMod 2)) a = b
  fin_cases b <;> decide

private theorem rotationResidue_neg (n : ℕ) (a : ZMod (2 * n)) :
    rotationResidue n (-a) = rotationResidue n a := by
  rw [map_neg]
  exact neg_eq_of_add_eq_zero_left (rotationResidue_add_self n a)

private theorem rotationResidue_half (n : ℕ) (hn : Odd n) :
    rotationResidue n n = 2 := by
  rcases hn with ⟨k, rfl⟩
  change doubleResidue ((ZMod.castHom (dvd_mul_right 2 (2 * k + 1)) (ZMod 2)) _) = 2
  rw [map_natCast]
  have h : ((2 * k + 1 : ℕ) : ZMod 2) = 1 := by simp [show (2 : ZMod 2) = 0 by decide]
  rw [h]
  rfl

/-- The character with rotation generator sent to 2 and off-circle generator to 1. -/
def quarticCharacter (n : ℕ) (hn : Odd n) : QuaternionGroup n →* Multiplicative (ZMod 4) where
  toFun
    | .a j => Multiplicative.ofAdd (rotationResidue n j)
    | .xa j => Multiplicative.ofAdd (1 + rotationResidue n j)
  map_one' := congrArg Multiplicative.ofAdd (map_zero _)
  map_mul' x y := by
    cases x with
    | a i =>
      cases y with
      | a j => exact congrArg Multiplicative.ofAdd (map_add _ _ _)
      | xa j =>
        change Multiplicative.ofAdd (1 + rotationResidue n (j - i)) =
          Multiplicative.ofAdd (rotationResidue n i + (1 + rotationResidue n j))
        rw [sub_eq_add_neg, map_add (rotationResidue n), rotationResidue_neg]
        congr 1
        ac_rfl
    | xa i =>
      cases y with
      | a j =>
        change Multiplicative.ofAdd (1 + rotationResidue n (i + j)) =
          Multiplicative.ofAdd (1 + rotationResidue n i + rotationResidue n j)
        rw [map_add (rotationResidue n), add_assoc]
      | xa j =>
        change Multiplicative.ofAdd (rotationResidue n (n + j - i)) =
          Multiplicative.ofAdd ((1 + rotationResidue n i) + (1 + rotationResidue n j))
        rw [sub_eq_add_neg, map_add (rotationResidue n), map_add (rotationResidue n),
          rotationResidue_neg, rotationResidue_half n hn]
        congr 1
        ring

/-- The rotation formula uses the canonical residue modulo two, not a cast modulo four. -/
theorem quarticCharacter_a (n : ℕ) (hn : Odd n) (j : ZMod (2 * n)) :
    quarticCharacter n hn (.a j) = Multiplicative.ofAdd
      (2 * (((ZMod.castHom (dvd_mul_right 2 n) (ZMod 2)) j).val : ZMod 4)) := rfl

theorem quarticCharacter_xa (n : ℕ) (hn : Odd n) (j : ZMod (2 * n)) :
    quarticCharacter n hn (.xa j) = Multiplicative.ofAdd
      (1 + 2 * (((ZMod.castHom (dvd_mul_right 2 n) (ZMod 2)) j).val : ZMod 4)) := rfl

/-- Reduction of the quartic character is the accepted parity character. -/
theorem quarticCharacter_reduce_mod_two (n : ℕ) (hn : Odd n) (g : QuaternionGroup n) :
    (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)) (quarticCharacter n hn g).toAdd =
      (parity n g).toAdd := by
  cases g with
  | a j =>
    rw [quarticCharacter_a]
    change (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2))
      (2 * (((ZMod.castHom (dvd_mul_right 2 n) (ZMod 2)) j).val : ZMod 4)) = 0
    rw [map_mul, map_ofNat, show (2 : ZMod 2) = 0 by decide, zero_mul]
  | xa j =>
    rw [quarticCharacter_xa]
    change (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2))
      (1 + 2 * (((ZMod.castHom (dvd_mul_right 2 n) (ZMod 2)) j).val : ZMod 4)) = 1
    rw [map_add, map_one, map_mul, map_ofNat, show (2 : ZMod 2) = 0 by decide,
      zero_mul, add_zero]

/-- The central sign has quartic character 2. -/
theorem quarticCharacter_half (n : ℕ) (hn : Odd n) :
    quarticCharacter n hn (.a n) = Multiplicative.ofAdd 2 :=
  congrArg Multiplicative.ofAdd (rotationResidue_half n hn)

/-- Every odd quartic residue occurs on the off-circle coset. -/
theorem quarticCharacter_xa_surjective_odd (n : ℕ) (hn : Odd n) (r : ZMod 4)
    (hr : (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)) r = 1) :
    ∃ j : ZMod (2 * n), quarticCharacter n hn (.xa j) = Multiplicative.ofAdd r := by
  fin_cases r
  · exact (by decide : ¬ (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)) 0 = 1) hr |>.elim
  · exact ⟨0, by rw [quarticCharacter_xa, map_zero]; rfl⟩
  · exact (by decide : ¬ (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)) 2 = 1) hr |>.elim
  · exact ⟨1, by rw [quarticCharacter_xa, map_one]; rfl⟩

/-- The normalized quartic character is onto. -/
theorem quarticCharacter_surjective (n : ℕ) (hn : Odd n) :
    Function.Surjective (quarticCharacter n hn) := by
  intro r
  fin_cases r
  · exact ⟨1, map_one _⟩
  · exact ⟨.xa 0, by rw [quarticCharacter_xa, map_zero]; rfl⟩
  · exact ⟨.a n, quarticCharacter_half n hn⟩
  · exact ⟨.xa 1, by rw [quarticCharacter_xa, map_one]; rfl⟩

end QuaternionGroup
