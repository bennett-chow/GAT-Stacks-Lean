/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow
-/
import RicciFlow.NumberTheory.DedekindSum.Basic

/-!
# Exact Dedekind-sum calibrations

These are equalities of the independently defined rational finite sums. They
calibrate the later lens-space eta formula `eta = -4 * dedekindSumRat q p`;
they do not themselves assert an analytic eta theorem. The finite computations
use kernel reduction, not native evaluation or an external rational oracle.
-/

namespace DedekindSum

@[simp]
theorem dedekindSumRat_modulus_two (q : ℤ) : dedekindSumRat q 2 = 0 := by
  have hf : ∀ k : ZMod 2, residueSawtooth 2 k = 0 := by decide +kernel
  simp [dedekindSumRat_eq_sum, hf]

theorem dedekindSumRat_one_three : dedekindSumRat 1 3 = 1 / 18 := by
  decide +kernel

theorem dedekindSumRat_two_three : dedekindSumRat 2 3 = -1 / 18 := by
  decide +kernel

theorem dedekindSumRat_one_four : dedekindSumRat 1 4 = 1 / 8 := by
  decide +kernel

theorem dedekindSumRat_one_five : dedekindSumRat 1 5 = 1 / 5 := by
  decide +kernel

theorem dedekindSumRat_two_five : dedekindSumRat 2 5 = 0 := by
  decide +kernel

theorem dedekindSumRat_two_seven : dedekindSumRat 2 7 = 1 / 14 := by
  decide +kernel

theorem dedekindSumRat_neg_two_seven : dedekindSumRat (-2) 7 = -1 / 14 := by
  rw [dedekindSumRat_neg, dedekindSumRat_two_seven]
  norm_num

end DedekindSum
