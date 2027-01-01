/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.NumberTheory.DedekindSum.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Data.Rat.BigOperators

/-! # Executable Möbius transforms of rational Dedekind sums -/

namespace DedekindSum

open scoped ArithmeticFunction.Moebius

/-- The exact rational primitive contribution, before the geometric factor of four. -/
def primitiveSumRat (q : ℤ) (d : ℕ) : ℚ :=
  ∑ e ∈ d.divisors, (μ (d / e) : ℚ) * e * dedekindSumRat q e

@[simp]
theorem primitiveSumRat_zero (q : ℤ) : primitiveSumRat q 0 = 0 := by
  simp [primitiveSumRat]

@[simp]
theorem primitiveSumRat_one (q : ℤ) : primitiveSumRat q 1 = 0 := by
  simp [primitiveSumRat]

theorem primitiveSumRat_cast {K : Type*} [DivisionRing K] [CharZero K] (q : ℤ) (d : ℕ) :
    (primitiveSumRat q d : K) =
      ∑ e ∈ d.divisors, (μ (d / e) : K) * e * (dedekindSumRat q e : K) := by
  simp [primitiveSumRat]

theorem primitiveSumRat_neg (q : ℤ) (d : ℕ) :
    primitiveSumRat (-q) d = -primitiveSumRat q d := by
  simp [primitiveSumRat, dedekindSumRat_neg, Finset.sum_neg_distrib]

/-- Integer representatives congruent modulo the subgroup order give the same contribution. -/
theorem primitiveSumRat_congr (d : ℕ) {q r : ℤ}
    (h : (q : ZMod d) = (r : ZMod d)) : primitiveSumRat q d = primitiveSumRat r d := by
  unfold primitiveSumRat
  apply Finset.sum_congr rfl
  intro e he
  have he' := (Nat.mem_divisors.mp he).1
  have hqr : (q : ZMod e) = (r : ZMod e) := by
    simpa only [map_intCast] using congrArg (ZMod.castHom he' (ZMod e)) h
  rw [dedekindSumRat_congr e hqr]

@[simp]
theorem primitiveSumRat_mod (q : ℤ) (d : ℕ) :
    primitiveSumRat (q % (d : ℤ)) d = primitiveSumRat q d :=
  primitiveSumRat_congr d (ZMod.intCast_mod q d)

/-- Plane interchange preserves every primitive contribution, including all divisors. -/
theorem primitiveSumRat_of_mul_eq_one (d : ℕ) (q r : ℤ)
    (hqr : (q : ZMod d) * (r : ZMod d) = 1) :
    primitiveSumRat q d = primitiveSumRat r d := by
  unfold primitiveSumRat
  apply Finset.sum_congr rfl
  intro e he
  have he' := (Nat.mem_divisors.mp he).1
  have h : (q : ZMod e) * (r : ZMod e) = 1 := by
    simpa only [map_mul, map_intCast, map_one] using
      congrArg (ZMod.castHom he' (ZMod e)) hqr
  rw [dedekindSumRat_of_mul_eq_one e q r h]

end DedekindSum
