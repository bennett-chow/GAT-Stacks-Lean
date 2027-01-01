/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.NumberTheory.DedekindSum.Primitive

/-! # Exact composite-order and primitive-contribution calibrations -/

namespace DedekindSum

theorem dedekindSumRat_five_twelve : dedekindSumRat 5 12 = -1 / 72 := by
  decide +kernel

theorem primitiveSumRat_five_two : primitiveSumRat 5 2 = 0 := by decide +kernel

theorem primitiveSumRat_five_three : primitiveSumRat 5 3 = -1 / 6 := by decide +kernel

theorem primitiveSumRat_five_four : primitiveSumRat 5 4 = 1 / 2 := by decide +kernel

theorem primitiveSumRat_five_six : primitiveSumRat 5 6 = -3 / 2 := by decide +kernel

theorem primitiveSumRat_five_twelve : primitiveSumRat 5 12 = 1 := by decide +kernel

theorem primitiveSumRat_neg_one_four : primitiveSumRat (-1) 4 = -1 / 2 := by decide +kernel

/-- Changing the integer representative by a multiple of twelve changes no primitive value. -/
theorem primitiveSumRat_seventeen_twelve : primitiveSumRat 17 12 = 1 := by
  calc
    primitiveSumRat 17 12 = primitiveSumRat 5 12 :=
      primitiveSumRat_congr 12 (by decide +kernel)
    _ = 1 := primitiveSumRat_five_twelve

end DedekindSum
