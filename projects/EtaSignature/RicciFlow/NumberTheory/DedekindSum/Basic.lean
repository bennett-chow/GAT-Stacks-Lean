/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Rational Dedekind sums

The sawtooth function is represented on the canonical finite residue ring `ZMod p`.
Its value at the zero residue is zero. The Dedekind sum is an exact rational finite
sum, with the otherwise unused modulus-zero branch explicitly set to zero.

For positive `p`, the definition agrees with the classical sum
`∑ k = 1, ..., p - 1, ((k / p)) * ((q * k / p))`. In particular it does not
define an eta invariant: the Fourier and spectral comparison theorems are separate.
-/

namespace DedekindSum

/-- The rational sawtooth function on a residue ring, zero at its zero residue. -/
def residueSawtooth (p : ℕ) (a : ZMod p) : ℚ :=
  if a = 0 then 0 else (a.val : ℚ) / (p : ℚ) - 1 / 2

/-- The exact rational Dedekind sum. Modulus zero is explicitly totalized to zero. -/
def dedekindSumRat (q : ℤ) (p : ℕ) : ℚ :=
  if hp : p = 0 then 0 else
    letI : NeZero p := ⟨hp⟩
    ∑ k : ZMod p, residueSawtooth p k * residueSawtooth p ((q : ZMod p) * k)

@[simp]
theorem residueSawtooth_zero (p : ℕ) : residueSawtooth p 0 = 0 := by
  simp [residueSawtooth]

/-- Evaluation at a nonzero residue. -/
theorem residueSawtooth_of_ne_zero (p : ℕ) {a : ZMod p} (ha : a ≠ 0) :
    residueSawtooth p a = (a.val : ℚ) / (p : ℚ) - 1 / 2 := by
  simp [residueSawtooth, ha]

/-- The residue function agrees with the usual rational sawtooth on `0 ≤ k < p`. -/
theorem residueSawtooth_natCast (p k : ℕ) (hk : k < p) :
    residueSawtooth p (k : ZMod p) =
      if k = 0 then 0 else (k : ℚ) / (p : ℚ) - 1 / 2 := by
  simp only [residueSawtooth, ← ZMod.val_eq_zero, ZMod.val_cast_of_lt hk]

@[simp]
theorem dedekindSumRat_modulus_zero (q : ℤ) : dedekindSumRat q 0 = 0 := by
  simp [dedekindSumRat]

/-- Unfolding the Dedekind sum over its canonical finite residue ring. -/
theorem dedekindSumRat_eq_sum (q : ℤ) (p : ℕ) [NeZero p] :
    dedekindSumRat q p =
      ∑ k : ZMod p, residueSawtooth p k * residueSawtooth p ((q : ZMod p) * k) := by
  simp [dedekindSumRat, NeZero.ne p]

@[simp]
theorem dedekindSumRat_modulus_one (q : ℤ) : dedekindSumRat q 1 = 0 := by
  rw [dedekindSumRat_eq_sum]
  have hz : ∀ a : ZMod 1, a = 0 := fun a => Subsingleton.elim a 0
  simp [hz]

/-- Negating a nontrivial-modulus residue negates its sawtooth value. -/
@[simp]
theorem residueSawtooth_neg (p : ℕ) [NeZero p] (a : ZMod p) :
    residueSawtooth p (-a) = -residueSawtooth p a := by
  by_cases ha : a = 0
  · simp [ha]
  have : NeZero a := ⟨ha⟩
  simp only [residueSawtooth, neg_eq_zero, ha, ↓reduceIte]
  rw [ZMod.val_neg_of_ne_zero, Nat.cast_sub (Nat.le_of_lt (ZMod.val_lt a))]
  have hp : (p : ℚ) ≠ 0 := by exact_mod_cast NeZero.ne p
  field_simp
  ring

/-- The zero Fourier mode of the residue sawtooth is zero. -/
theorem sum_residueSawtooth (p : ℕ) [NeZero p] :
    ∑ a : ZMod p, residueSawtooth p a = 0 := by
  have h := Equiv.sum_comp (Equiv.neg (ZMod p)) (residueSawtooth p)
  simp only [Equiv.neg_apply, residueSawtooth_neg, Finset.sum_neg_distrib] at h
  linarith

@[simp]
theorem dedekindSumRat_zero (p : ℕ) : dedekindSumRat 0 p = 0 := by
  by_cases hp : p = 0
  · simp [hp]
  have : NeZero p := ⟨hp⟩
  simp [dedekindSumRat_eq_sum]

/-- Congruent parameters have equal Dedekind sums. -/
theorem dedekindSumRat_congr (p : ℕ) {q r : ℤ}
    (h : (q : ZMod p) = (r : ZMod p)) : dedekindSumRat q p = dedekindSumRat r p := by
  by_cases hp : p = 0
  · simp [hp]
  have : NeZero p := ⟨hp⟩
  simp only [dedekindSumRat_eq_sum, h]

/-- Canonical reduction of the first argument modulo the second. -/
@[simp]
theorem dedekindSumRat_mod (q : ℤ) (p : ℕ) :
    dedekindSumRat (q % (p : ℤ)) p = dedekindSumRat q p :=
  dedekindSumRat_congr p (ZMod.intCast_mod q p)

/-- The first argument depends only on its residue class modulo the second. -/
theorem dedekindSumRat_add_mul (q m : ℤ) (p : ℕ) :
    dedekindSumRat (q + m * (p : ℤ)) p = dedekindSumRat q p := by
  by_cases hp : p = 0
  · simp [hp]
  have : NeZero p := ⟨hp⟩
  simp [dedekindSumRat_eq_sum]

/-- Negation of the lens parameter reverses the Dedekind sum. -/
@[simp]
theorem dedekindSumRat_neg (q : ℤ) (p : ℕ) :
    dedekindSumRat (-q) p = -dedekindSumRat q p := by
  by_cases hp : p = 0
  · simp [hp]
  have : NeZero p := ⟨hp⟩
  simp [dedekindSumRat_eq_sum, mul_neg, Finset.sum_neg_distrib]

/-- Replacing a unit parameter by its inverse leaves the Dedekind sum unchanged. -/
theorem dedekindSumRat_of_mul_eq_one (p : ℕ) (q r : ℤ)
    (hqr : (q : ZMod p) * (r : ZMod p) = 1) :
    dedekindSumRat q p = dedekindSumRat r p := by
  by_cases hp : p = 0
  · simp [hp]
  have : NeZero p := ⟨hp⟩
  rw [dedekindSumRat_eq_sum, dedekindSumRat_eq_sum]
  have he := Equiv.sum_comp
    (Units.mulLeft (Units.mkOfMulEqOne (q : ZMod p) (r : ZMod p) hqr))
    (fun k => residueSawtooth p k * residueSawtooth p ((r : ZMod p) * k))
  change (∑ k : ZMod p, residueSawtooth p ((q : ZMod p) * k) *
    residueSawtooth p ((r : ZMod p) * ((q : ZMod p) * k))) = _ at he
  have hrq : (r : ZMod p) * (q : ZMod p) = 1 := by simpa only [mul_comm] using hqr
  simp only [← mul_assoc, hrq, one_mul] at he
  simpa only [mul_comm] using he

end DedekindSum
