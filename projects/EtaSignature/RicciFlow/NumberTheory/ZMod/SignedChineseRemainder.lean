/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Data.ZMod.Units
import Mathlib.GroupTheory.OrderOfElement

/-! # The Chinese-remainder involution with signs plus and minus -/

namespace ZMod

/-- A computable simultaneous exponent, `+1` modulo `m` and, for `n > 0`,
`-1` modulo `n`. -/
def signedCrtExponent {m n : ℕ} (h : m.Coprime n) : ℕ :=
  (Nat.chineseRemainder h 1 (n - 1)).val

theorem signedCrtExponent_mod_left {m n : ℕ} (h : m.Coprime n) :
    signedCrtExponent h ≡ 1 [MOD m] :=
  (Nat.chineseRemainder h 1 (n - 1)).property.1

theorem signedCrtExponent_succ_mod_right {m n : ℕ} [NeZero n] (h : m.Coprime n) :
    signedCrtExponent h + 1 ≡ 0 [MOD n] := by
  have hn : n - 1 + 1 = n := Nat.sub_add_cancel (NeZero.pos n)
  have ht := (Nat.chineseRemainder h 1 (n - 1)).property.2.add_right 1
  rw [hn] at ht
  exact ht.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl n))

private theorem signedCrtExponent_mul_self_mod {m n : ℕ} [NeZero n]
    (h : m.Coprime n) : signedCrtExponent h * signedCrtExponent h ≡ 1 [MOD m * n] := by
  apply (Nat.modEq_and_modEq_iff_modEq_mul h).mp
  constructor
  · simpa only [mul_one] using (signedCrtExponent_mod_left h).mul (signedCrtExponent_mod_left h)
  · apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    have hs : (signedCrtExponent h : ZMod n) + 1 = 0 := by
      simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_zero] using
        (ZMod.natCast_eq_natCast_iff _ _ _).mpr (signedCrtExponent_succ_mod_right h)
    have he : (signedCrtExponent h : ZMod n) = -1 := eq_neg_of_add_eq_zero_left hs
    simp only [Nat.cast_mul, Nat.cast_one, he, neg_mul_neg, mul_one]

/-- The CRT sign involution, with its inverse explicitly equal to itself. -/
def signedCrtUnit {m n : ℕ} [NeZero n] (h : m.Coprime n) : (ZMod (m * n))ˣ where
  val := signedCrtExponent h
  inv := signedCrtExponent h
  val_inv := by
    simpa only [Nat.cast_mul, Nat.cast_one] using
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr (signedCrtExponent_mul_self_mod h)
  inv_val := by
    simpa only [Nat.cast_mul, Nat.cast_one] using
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr (signedCrtExponent_mul_self_mod h)

@[simp] theorem signedCrtUnit_val {m n : ℕ} [NeZero n] (h : m.Coprime n) :
    (signedCrtUnit h : ZMod (m * n)) = signedCrtExponent h := rfl

@[simp] theorem signedCrtUnit_inv {m n : ℕ} [NeZero n] (h : m.Coprime n) :
    (signedCrtUnit h)⁻¹ = signedCrtUnit h := by
  apply Units.ext
  rfl

/-- The sign involution fixes an element whose period divides the left modulus. -/
theorem pow_signedCrtExponent_left {M : Type*} [Monoid M] {x : M} {m n : ℕ}
    (h : m.Coprime n) (hx : x ^ m = 1) : x ^ signedCrtExponent h = x := by
  simpa only [pow_one] using pow_eq_pow_of_modEq (signedCrtExponent_mod_left h) hx

/-- The sign involution inverts an element whose period divides the right modulus. -/
theorem pow_signedCrtExponent_right {M : Type*} [Group M] {x : M} {m n : ℕ}
    [NeZero n] (h : m.Coprime n) (hx : x ^ n = 1) : x ^ signedCrtExponent h = x⁻¹ := by
  have hp := pow_eq_pow_of_modEq (signedCrtExponent_succ_mod_right h) hx
  rw [pow_succ, pow_zero] at hp
  exact eq_inv_of_mul_eq_one_left hp

end ZMod
