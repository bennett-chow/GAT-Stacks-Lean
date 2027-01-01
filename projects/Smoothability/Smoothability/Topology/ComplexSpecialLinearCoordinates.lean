/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.Group.Matrix
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FunProp

/-! # Global coordinates for the complex special linear group in dimension two

The first column is a nonzero complex vector. Its canonical determinant-one companion and
one complex shear coordinate recover the second column. The resulting maps will give the
actual special linear group, with its matrix topology, a product homeomorphism.
-/

public section
noncomputable section

open Complex
open scoped MatrixGroups ComplexConjugate

namespace Smoothability

/-- The nonzero first-column space with its actual subspace topology. -/
abbrev NonzeroComplexPair := {v : ℂ × ℂ // v ≠ 0}

/-- Hermitian squared length, expressed as a complex scalar for exact coordinate formulas. -/
@[expose] def complexPairDenominator (v : ℂ × ℂ) : ℂ :=
  v.1 * conj v.1 + v.2 * conj v.2

/-- The denominator is the positive real squared length of the nonzero first column. -/
theorem complexPairDenominator_ne_zero (v : NonzeroComplexPair) :
    complexPairDenominator v.val ≠ 0 := by
  have hv : 0 < ‖v.val.1‖ ^ 2 + ‖v.val.2‖ ^ 2 := by
    by_contra h
    have h1 : ‖v.val.1‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖v.val.2‖]
    have h2 : ‖v.val.2‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖v.val.1‖]
    apply v.property
    apply Prod.ext
    · exact norm_eq_zero.mp (sq_eq_zero_iff.mp h1)
    · exact norm_eq_zero.mp (sq_eq_zero_iff.mp h2)
  have he : complexPairDenominator v.val =
      ((‖v.val.1‖ ^ 2 + ‖v.val.2‖ ^ 2 : ℝ) : ℂ) := by
    simp only [complexPairDenominator, Complex.mul_conj', Complex.ofReal_add,
      Complex.ofReal_pow]
  rw [he]
  exact_mod_cast ne_of_gt hv

/-- A determinant-one matrix built from its nonzero first column and a complex shear. -/
@[expose] def complexSpecialLinearFromCoordinates (p : NonzeroComplexPair × ℂ) : SL(2, ℂ) :=
  ⟨!![p.1.val.1, -conj p.1.val.2 / complexPairDenominator p.1.val + p.2 * p.1.val.1;
      p.1.val.2, conj p.1.val.1 / complexPairDenominator p.1.val + p.2 * p.1.val.2], by
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    field_simp [complexPairDenominator_ne_zero p.1]
    simp only [complexPairDenominator]
    ring⟩

/-- A determinant-one matrix has a nonzero actual first column. -/
theorem complexSpecialLinear_firstColumn_ne_zero (A : SL(2, ℂ)) :
    (A 0 0, A 1 0) ≠ (0 : ℂ × ℂ) := by
  intro h
  have h0 := congrArg Prod.fst h
  have h1 := congrArg Prod.snd h
  have hd := A.property
  rw [Matrix.det_fin_two] at hd
  change A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 at hd
  simp only [Prod.fst_zero, Prod.snd_zero] at h0 h1
  rw [h0, h1, zero_mul, mul_zero, sub_zero] at hd
  exact zero_ne_one hd

/-- The inverse coordinates are the original first column and its Hermitian shear coefficient. -/
@[expose] def complexSpecialLinearCoordinates (A : SL(2, ℂ)) : NonzeroComplexPair × ℂ :=
  (⟨(A 0 0, A 1 0), complexSpecialLinear_firstColumn_ne_zero A⟩,
    (conj (A 0 0) * A 0 1 + conj (A 1 0) * A 1 1) /
      complexPairDenominator (A 0 0, A 1 0))

/-- The two actual column coordinates reconstruct every determinant-one complex matrix. -/
theorem complexSpecialLinearFromCoordinates_coordinates (A : SL(2, ℂ)) :
    complexSpecialLinearFromCoordinates (complexSpecialLinearCoordinates A) = A := by
  have hn := complexPairDenominator_ne_zero (complexSpecialLinearCoordinates A).1
  change complexPairDenominator (A 0 0, A 1 0) ≠ 0 at hn
  have hd : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by
    simpa only [Matrix.det_fin_two] using A.property
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j
  · rfl
  · change -conj (A 1 0) / complexPairDenominator (A 0 0, A 1 0) +
      ((conj (A 0 0) * A 0 1 + conj (A 1 0) * A 1 1) /
        complexPairDenominator (A 0 0, A 1 0)) * A 0 0 = A 0 1
    field_simp [hn]
    dsimp [complexPairDenominator]
    linear_combination conj (A 1 0) * hd
  · rfl
  · change conj (A 0 0) / complexPairDenominator (A 0 0, A 1 0) +
      ((conj (A 0 0) * A 0 1 + conj (A 1 0) * A 1 1) /
        complexPairDenominator (A 0 0, A 1 0)) * A 1 0 = A 1 1
    field_simp [hn]
    dsimp [complexPairDenominator]
    linear_combination -conj (A 0 0) * hd

/-- Every nonzero first column and shear is recovered without a quotient ambiguity. -/
theorem complexSpecialLinearCoordinates_fromCoordinates (p : NonzeroComplexPair × ℂ) :
    complexSpecialLinearCoordinates (complexSpecialLinearFromCoordinates p) = p := by
  apply Prod.ext
  · rfl
  · change (conj p.1.val.1 *
      (-conj p.1.val.2 / complexPairDenominator p.1.val + p.2 * p.1.val.1) +
      conj p.1.val.2 *
      (conj p.1.val.1 / complexPairDenominator p.1.val + p.2 * p.1.val.2)) /
      complexPairDenominator p.1.val = p.2
    field_simp [complexPairDenominator_ne_zero p.1]
    simp only [complexPairDenominator]
    ring

end Smoothability
