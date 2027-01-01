/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.NumberTheory.ZMod.SignedChineseRemainder
import Mathlib.Data.Nat.Prime.Basic

/-! # The half-period residue of a signed CRT exponent -/

namespace ZMod

/-- A right modulus divisible by four forces the signed CRT exponent into the
half-period residue of the odd left modulus. -/
theorem signedCrtExponent_mod_four_mul {m n : ℕ} [NeZero n]
    (h : m.Coprime n) (hn : 4 ∣ n) :
    signedCrtExponent h ≡ 2 * m + 1 [MOD 4 * m] := by
  have h4 : m.Coprime 4 := h.of_dvd_right hn
  have hm : m % 2 = 1 := Nat.odd_iff.mp
    ((h4.of_dvd_right (by decide : 2 ∣ 4)).odd_of_right)
  apply (Nat.modEq_and_modEq_iff_modEq_mul h4.symm).mp
  constructor
  · have hs := (signedCrtExponent_succ_mod_right h).of_dvd hn
    change (signedCrtExponent h + 1) % 4 = 0 % 4 at hs
    change signedCrtExponent h % 4 = (2 * m + 1) % 4
    omega
  · exact (signedCrtExponent_mod_left h).trans (by simp [Nat.ModEq])

end ZMod
