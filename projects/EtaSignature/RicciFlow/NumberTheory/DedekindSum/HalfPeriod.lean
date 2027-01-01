/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.NumberTheory.DedekindSum.AddOne

/-! # Cancellation of the two half-period Dedekind sums -/

namespace DedekindSum

/-- A half-period residue makes the difference of the two full sums constant.
This is an arithmetic identity and has no group-action or eta assumptions. -/
theorem dedekindSumRat_half_period_combination (m Q : ℕ) (hm : 0 < m)
    (hQ : Q ≡ 2 * m + 1 [MOD 4 * m]) :
    2 * dedekindSumRat (Q : ℤ) (2 * m) -
      4 * dedekindSumRat (Q : ℤ) (4 * m) = (1 / 2 : ℚ) := by
  have hhalf : Q ≡ 1 [MOD 2 * m] := by
    apply (hQ.of_dvd (show 2 * m ∣ 4 * m from ⟨2, by ring⟩)).trans
    simp [Nat.ModEq]
  have h1 : dedekindSumRat (Q : ℤ) (2 * m) = dedekindSumRat 1 (2 * m) := by
    apply dedekindSumRat_congr
    simpa only [Int.cast_natCast, Int.cast_one, Nat.cast_one] using
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr hhalf
  have h2 : dedekindSumRat (Q : ℤ) (4 * m) =
      dedekindSumRat (2 * (m : ℤ) + 1) (4 * m) := by
    apply dedekindSumRat_congr
    simpa only [Int.cast_natCast, Int.cast_add, Int.cast_mul, Int.cast_ofNat,
      Int.cast_one, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr hQ
  have h3 := dedekindSumRat_add_one_of_dvd 2 (2 * m) (by decide) (by omega)
    (dvd_mul_right 2 m)
  norm_num [Nat.cast_mul, ← Nat.mul_assoc] at h3
  rw [h1, h2, h3, dedekindSumRat_one _ (by omega)]
  push_cast
  ring

end DedekindSum
