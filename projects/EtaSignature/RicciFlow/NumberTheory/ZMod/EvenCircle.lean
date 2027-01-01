/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.NumberTheory.ZMod.CharacterRestriction

/-! # Powers and central signs in canonical cyclic circle characters -/

namespace ZMod

/-- Raising the canonical character to a divisor-index power gives the
canonical character of the projected residue. -/
theorem toCircle_pow_divisor {d e : ℕ} [NeZero d] [NeZero e]
    (he : e ∣ d) (a : ZMod d) :
    toCircle a ^ (d / e) = toCircle (castHom he (ZMod e) a) := by
  have h := toCircle_divisor_mul he a 1
  simpa only [Nat.mul_one, Nat.cast_mul, Nat.cast_one, mul_one, one_mul,
    ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_comm] using h

/-- The halfway residue is exactly the negative unit, with the fixed character convention. -/
theorem toCircle_half (m : ℕ) [NeZero m] :
    toCircle (m : ZMod (2 * m)) = -1 := by
  apply Subtype.ext
  rw [toCircle_natCast]
  have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have he : 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) / ((2 * m : ℕ) : ℂ) =
      Real.pi * Complex.I := by
    push_cast
    field_simp
  rw [he, Complex.exp_pi_mul_I]
  rfl

end ZMod
