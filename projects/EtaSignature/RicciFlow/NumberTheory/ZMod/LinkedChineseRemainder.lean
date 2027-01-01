/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.NumberTheory.ZMod.SignedChineseRemainder

/-! # The CRT involution for parity-linked two-sided actions -/

namespace ZMod

/-- The linked exponent is `2m+1` modulo `4m` and `-1` modulo `n`. -/
def linkedCrtExponent {m n : ℕ} (h : (4 * m).Coprime n) : ℕ :=
  (Nat.chineseRemainder h (2 * m + 1) (n - 1)).val

theorem linkedCrtExponent_mod_left {m n : ℕ} (h : (4 * m).Coprime n) :
    linkedCrtExponent h ≡ 2 * m + 1 [MOD 4 * m] :=
  (Nat.chineseRemainder h (2 * m + 1) (n - 1)).property.1

theorem linkedCrtExponent_succ_mod_right {m n : ℕ} [NeZero n]
    (h : (4 * m).Coprime n) : linkedCrtExponent h + 1 ≡ 0 [MOD n] := by
  have hn : n - 1 + 1 = n := Nat.sub_add_cancel (NeZero.pos n)
  have ht := (Nat.chineseRemainder h (2 * m + 1) (n - 1)).property.2.add_right 1
  rw [hn] at ht
  exact ht.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl n))

private theorem linkedCrtExponent_mul_self_mod {m n : ℕ} [NeZero n]
    (h : (4 * m).Coprime n) :
    linkedCrtExponent h * linkedCrtExponent h ≡ 1 [MOD (4 * m) * n] := by
  apply (Nat.modEq_and_modEq_iff_modEq_mul h).mp
  constructor
  · apply ((linkedCrtExponent_mod_left h).mul (linkedCrtExponent_mod_left h)).trans
    have he : (2 * m + 1) * (2 * m + 1) = 1 + (m + 1) * (4 * m) := by ring
    rw [he]
    simp [Nat.ModEq, Nat.add_mod]
  · apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    have hs : (linkedCrtExponent h : ZMod n) + 1 = 0 := by
      simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_zero] using
        (ZMod.natCast_eq_natCast_iff _ _ _).mpr (linkedCrtExponent_succ_mod_right h)
    have he : (linkedCrtExponent h : ZMod n) = -1 := eq_neg_of_add_eq_zero_left hs
    simp only [Nat.cast_mul, Nat.cast_one, he, neg_mul_neg, mul_one]

/-- The computational linked CRT unit has itself as inverse. -/
def linkedCrtUnit {m n : ℕ} [NeZero n] (h : (4 * m).Coprime n) :
    (ZMod ((4 * m) * n))ˣ where
  val := linkedCrtExponent h
  inv := linkedCrtExponent h
  val_inv := by
    simpa only [Nat.cast_mul, Nat.cast_one] using
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr (linkedCrtExponent_mul_self_mod h)
  inv_val := by
    simpa only [Nat.cast_mul, Nat.cast_one] using
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr (linkedCrtExponent_mul_self_mod h)

@[simp] theorem linkedCrtUnit_val {m n : ℕ} [NeZero n] (h : (4 * m).Coprime n) :
    (linkedCrtUnit h : ZMod ((4 * m) * n)) = linkedCrtExponent h := rfl

/-- On the rotation fiber the linked exponent fixes the left phase. -/
theorem linkedCrtExponent_mod_half_left {m n : ℕ} (h : (4 * m).Coprime n) :
    linkedCrtExponent h ≡ 1 [MOD 2 * m] := by
  have ht := (linkedCrtExponent_mod_left h).of_dvd (show 2 * m ∣ 4 * m from ⟨2, by ring⟩)
  apply ht.trans
  simp [Nat.ModEq]

/-- The negative congruence extends to `2n`, retaining the shared central sign. -/
theorem linkedCrtExponent_succ_mod_twice_right {m n : ℕ} [NeZero n]
    (h : (4 * m).Coprime n) : linkedCrtExponent h + 1 ≡ 0 [MOD 2 * n] := by
  apply (Nat.modEq_and_modEq_iff_modEq_mul
    (h.of_dvd_left (show 2 ∣ 4 * m by omega))).mp
  refine ⟨?_, linkedCrtExponent_succ_mod_right h⟩
  have ht := ((linkedCrtExponent_mod_left h).of_dvd
    (show 2 ∣ 4 * m by omega)).add_right 1
  apply ht.trans
  simp [Nat.ModEq, Nat.add_mod]

/-- Even `m` gives the required exponent one on the off-circle quarter turn. -/
theorem linkedCrtExponent_mod_four {m n : ℕ} (h : (4 * m).Coprime n)
    (hm : Even m) : linkedCrtExponent h ≡ 1 [MOD 4] := by
  have ht := (linkedCrtExponent_mod_left h).of_dvd (dvd_mul_right 4 m)
  apply ht.trans
  obtain ⟨k, rfl⟩ := hm
  simp [Nat.ModEq, Nat.add_mod, Nat.mul_mod]
  omega

end ZMod
