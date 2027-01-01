/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.NumberTheory.DedekindSum.AddOne
import RicciFlow.EtaSignature.TetrahedralLinkFamilyDefect

/-! # Closed formula for every positive odd linked tetrahedral parameter -/

namespace RicciFlow.EtaSignature
open DedekindSum

private theorem first_sum (n : ℕ) (hn : 0 < n) :
    dedekindSumRat (6 * (n : ℤ) + 1) (6 * n) =
      (n : ℚ) / 2 - 1 / 4 + 1 / (36 * n) := by
  have h := dedekindSumRat_add_one_of_dvd 1 (6 * n) (by decide) (by omega) (one_dvd _)
  norm_num [Nat.cast_mul] at h
  convert h using 1
  ring

private theorem second_sum (n : ℕ) (hn : 0 < n) :
    dedekindSumRat (6 * (n : ℤ) + 1) (12 * n) =
      (n : ℚ) / 4 - 1 / 4 + 1 / (72 * n) := by
  have h := dedekindSumRat_add_one_of_dvd 2 (6 * n) (by decide) (by omega)
    (dvd_mul_right 2 (3 * n) |>.trans (dvd_of_eq (by omega)))
  norm_num [Nat.cast_mul, ← Nat.mul_assoc] at h
  convert h using 1
  ring

private theorem third_sum (n : ℕ) (hn : 0 < n) :
    dedekindSumRat (6 * (n : ℤ) + 1) (18 * n) =
      (n : ℚ) / 6 - 1 / 4 + 1 / (108 * n) := by
  have h := dedekindSumRat_add_one_of_dvd 3 (6 * n) (by decide) (by omega)
    (dvd_mul_right 3 (2 * n) |>.trans (dvd_of_eq (by omega)))
  norm_num [Nat.cast_mul, ← Nat.mul_assoc] at h
  convert h using 1
  ring

private theorem closed_combination (n : ℕ) (hn : 0 < n) :
    2 * dedekindSumRat (6 * (n : ℤ) + 1) (6 * n) -
      2 * dedekindSumRat (6 * (n : ℤ) + 1) (12 * n) -
      4 * dedekindSumRat (6 * (n : ℤ) + 1) (18 * n) =
      1 - (n : ℚ) / 6 - 1 / (108 * n) := by
  rw [first_sum n hn, second_sum n hn, third_sum n hn]
  ring

/-- The canonical executable evaluator of the actual linked tetrahedral action has
this closed rational value for every positive odd parameter, including multiples of three. -/
theorem tetrahedralLinkFamilyEta_closedFormula (n : ℕ) [NeZero n] (hn : Odd n) :
    tetrahedralLinkFamilyEta n hn =
      (1 : ℚ) - (n : ℚ) / 6 - 1 / (108 * (n : ℚ)) := by
  rw [tetrahedralLinkFamilyEta_eq_dedekind]
  exact closed_combination n (NeZero.pos n)

end RicciFlow.EtaSignature
