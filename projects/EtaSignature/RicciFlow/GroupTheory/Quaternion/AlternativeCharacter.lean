/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.GroupTheory.SpecificGroups.Quaternion
import RicciFlow.NumberTheory.ZMod.OddDouble

/-! # The two alternative binary characters of an even generalized quaternion group -/

namespace QuaternionGroup

private theorem parity_neg (n : ℕ) (j : ZMod (2 * n)) :
    ZMod.OddDouble.parity n (-j) = ZMod.OddDouble.parity n j := by
  rw [map_neg]
  have h : ∀ z : ZMod 2, -z = z := by decide
  exact h _

/-- The binary character sending the rotation generator to 1 and the off-circle
zero-index generator to the chosen residue. -/
def alternativeCharacter (n : ℕ) (hn : Even n) (ε : ZMod 2) :
    QuaternionGroup n →* Multiplicative (ZMod 2) where
  toFun
    | .a j => Multiplicative.ofAdd (ZMod.OddDouble.parity n j)
    | .xa j => Multiplicative.ofAdd (ε + ZMod.OddDouble.parity n j)
  map_one' := congrArg Multiplicative.ofAdd (map_zero _)
  map_mul' x y := by
    have hhalf : ZMod.OddDouble.parity n n = 0 := by
      change (ZMod.castHom (dvd_mul_right 2 n) (ZMod 2)) (n : ZMod (2 * n)) = 0
      rw [map_natCast]
      exact hn.natCast_zmod_two
    have heps : ε + ε = 0 := by
      have h : ∀ z : ZMod 2, z + z = 0 := by decide
      exact h ε
    cases x with
    | a i =>
      cases y with
      | a j => exact congrArg Multiplicative.ofAdd (map_add _ _ _)
      | xa j =>
        change Multiplicative.ofAdd (ε + ZMod.OddDouble.parity n (j - i)) =
          Multiplicative.ofAdd (ZMod.OddDouble.parity n i + (ε + ZMod.OddDouble.parity n j))
        rw [sub_eq_add_neg, map_add (ZMod.OddDouble.parity n), parity_neg]
        congr 1
        ac_rfl
    | xa i =>
      cases y with
      | a j =>
        change Multiplicative.ofAdd (ε + ZMod.OddDouble.parity n (i + j)) =
          Multiplicative.ofAdd (ε + ZMod.OddDouble.parity n i + ZMod.OddDouble.parity n j)
        rw [map_add (ZMod.OddDouble.parity n), add_assoc]
      | xa j =>
        change Multiplicative.ofAdd (ZMod.OddDouble.parity n (n + j - i)) =
          Multiplicative.ofAdd ((ε + ZMod.OddDouble.parity n i) +
            (ε + ZMod.OddDouble.parity n j))
        rw [sub_eq_add_neg, map_add (ZMod.OddDouble.parity n),
          map_add (ZMod.OddDouble.parity n), parity_neg, hhalf, zero_add]
        congr 1
        calc
          _ = (ε + ε) + (ZMod.OddDouble.parity n i + ZMod.OddDouble.parity n j) := by
            rw [heps, zero_add, add_comm]
          _ = _ := by ac_rfl

theorem alternativeCharacter_a (n : ℕ) (hn : Even n) (ε : ZMod 2) (j : ZMod (2 * n)) :
    alternativeCharacter n hn ε (.a j) =
      Multiplicative.ofAdd (ZMod.OddDouble.parity n j) := rfl

theorem alternativeCharacter_xa (n : ℕ) (hn : Even n) (ε : ZMod 2) (j : ZMod (2 * n)) :
    alternativeCharacter n hn ε (.xa j) =
      Multiplicative.ofAdd (ε + ZMod.OddDouble.parity n j) := rfl

/-- The central sign is in the kernel of either alternative character. -/
theorem alternativeCharacter_half (n : ℕ) (hn : Even n) (ε : ZMod 2) :
    alternativeCharacter n hn ε (.a n) = 1 := by
  rw [alternativeCharacter_a]
  apply congrArg Multiplicative.ofAdd
  change (ZMod.castHom (dvd_mul_right 2 n) (ZMod 2)) (n : ZMod (2 * n)) = 0
  rw [map_natCast]
  exact hn.natCast_zmod_two

/-- The off-circle restriction meets both binary character fibers. -/
theorem alternativeCharacter_xa_surjective (n : ℕ) (hn : Even n) (ε : ZMod 2)
    (r : Multiplicative (ZMod 2)) :
    ∃ j : ZMod (2 * n), alternativeCharacter n hn ε (.xa j) = r := by
  refine ⟨((r.toAdd - ε).val : ZMod (2 * n)), ?_⟩
  rw [alternativeCharacter_xa]
  apply Multiplicative.toAdd.injective
  change ε + (ZMod.castHom (dvd_mul_right 2 n) (ZMod 2))
    ((r.toAdd - ε).val : ZMod (2 * n)) = r.toAdd
  rw [map_natCast, ZMod.natCast_zmod_val]
  rw [← add_sub_assoc, add_sub_cancel_left]

/-- Both alternative characters are onto. -/
theorem alternativeCharacter_surjective (n : ℕ) (hn : Even n) (ε : ZMod 2) :
    Function.Surjective (alternativeCharacter n hn ε) := by
  intro r
  obtain ⟨j, hj⟩ := alternativeCharacter_xa_surjective n hn ε r
  exact ⟨.xa j, hj⟩

end QuaternionGroup
