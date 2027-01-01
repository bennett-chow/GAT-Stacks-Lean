/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow
-/
import RicciFlow.NumberTheory.DedekindSum.Basic
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent

/-!
# The finite Fourier--Dedekind identity

The rational Dedekind sum is defined in `Basic` independently of cotangent and eta
invariants. This file proves the analytic-to-rational comparison by finite Fourier
analysis on `ZMod p`. Mathlib uses the negative-exponential DFT, so the transform
of the residue sawtooth is `I / 2` times the cotangent. Its zero mode is zero.

`cotangent_sum` is the public integer-parameter calculation interface. The modulus
assumption `[NeZero p]` includes `p = 1`; the sum includes the zero residue, whose
cotangent is zero under Lean's totalized division. No classification, APS theorem,
or spectral eta identity is assumed in the proof.
-/

open scoped BigOperators
open Finset Complex

namespace DedekindSum

private lemma weighted_geom (z : ℂ) (n : ℕ) :
  (1-z) * (∑ k ∈ range n, (k : ℂ) * z ^ k) = z * (∑ k ∈ range n, z ^ k) - (n : ℂ) * z ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [sum_range_succ, Nat.cast_add, Nat.cast_one, pow_succ]
    linear_combination ih

private lemma zmod_sum_range {p : ℕ} [NeZero p] (f : ZMod p → ℂ) :
  (∑ k : ZMod p, f k) = ∑ k ∈ range p, f (k : ZMod p) := by
  rw [← Fin.sum_univ_eq_sum_range]
  exact (Fintype.sum_equiv (ZMod.finEquiv p).toEquiv _ _ (fun k => by
    cases p with
    | zero => exact Fin.elim0 k
    | succ n => exact congrArg f (ZMod.natCast_zmod_val (n := n+1) k))).symm

private lemma dft_pair {p : ℕ} [NeZero p] (f g : ZMod p → ℂ) :
  (∑ k, ZMod.dft f k * g k) = ∑ k, f k * ZMod.dft g k := by
  simp only [ZMod.dft_apply, smul_eq_mul, sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro k hk
  apply sum_congr rfl
  intro j hj
  rw [mul_comm j k]
  ring

private lemma char_nat_mul {p : ℕ} [NeZero p] (k : ZMod p) (j : ℕ) :
  ZMod.stdAddChar ((j : ZMod p) * k) = ZMod.stdAddChar k ^ j := by
  simpa only [nsmul_eq_mul] using AddChar.map_nsmul_eq_pow ZMod.stdAddChar j k

private lemma char_pow_modulus {p : ℕ} [NeZero p] (k : ZMod p) :
  ZMod.stdAddChar k ^ p = 1 := by
  rw [← char_nat_mul]
  simp

private lemma char_ne_one {p : ℕ} [NeZero p] {k : ZMod p} (hk : k ≠ 0) :
  ZMod.stdAddChar k ≠ 1 := by
  intro h
  apply hk
  apply ZMod.injective_stdAddChar
  simpa using h

private lemma saw_complex_expansion {p : ℕ} (a : ZMod p) :
  (residueSawtooth p a : ℂ) = (a.val : ℂ) / (p : ℂ)-1 / 2+(if a = 0 then 1 / 2 else 0) := by
  by_cases ha : a = 0
  · simp [ha]
  · simp only [residueSawtooth, ha, ↓reduceIte, Rat.cast_sub, Rat.cast_div, Rat.cast_natCast,
      Rat.cast_one, Rat.cast_ofNat, add_zero]

private lemma dft_saw_odd {p : ℕ} [NeZero p] :
  Function.Odd (ZMod.dft (fun a : ZMod p => (residueSawtooth p a : ℂ))) := by
  apply ZMod.dft_odd_iff.mpr
  intro a
  simp

private lemma dft_saw_neg_formula {p : ℕ} [NeZero p] (k : ZMod p) (hk : k ≠ 0) :
  ZMod.dft (fun a : ZMod p => (residueSawtooth p a : ℂ)) (-k) =
  -(ZMod.stdAddChar k + 1) / (2 * (1-ZMod.stdAddChar k)) := by
  let z := ZMod.stdAddChar k
  have hz : z ≠ 1 := char_ne_one hk
  have hp : (p : ℂ)≠0 := by exact_mod_cast NeZero.ne p
  have hs : (∑ j ∈ range p, z ^ j)=0 := by rw [geom_sum_eq hz, char_pow_modulus]; simp
  have hw := weighted_geom z p
  rw [hs, char_pow_modulus] at hw
  have hw' : (∑ j ∈ range p, (j : ℂ) * z ^ j) = -(p : ℂ) / (1-z) := by
    apply (eq_div_iff (sub_ne_zero.mpr hz.symm)).mpr
    linear_combination hw
  have hsum : (∑ a : ZMod p, ZMod.stdAddChar (a * k)) = 0 := by
    rw [zmod_sum_range]
    simpa only [char_nat_mul] using hs
  have hweight : (∑ a : ZMod p, (a.val : ℂ) * ZMod.stdAddChar (a * k)) = -(p : ℂ) / (1-z) := by
    rw [zmod_sum_range]
    convert hw' using 1
    apply sum_congr rfl
    intro j hj
    rw [ZMod.val_natCast_of_lt (mem_range.mp hj), char_nat_mul]
  have hexpand : ZMod.dft (fun a : ZMod p => (residueSawtooth p a : ℂ)) (-k) =
     (∑ a : ZMod p, (a.val : ℂ) * ZMod.stdAddChar (a * k)) / (p : ℂ) -
     (∑ a : ZMod p, ZMod.stdAddChar (a * k)) / 2 + 1 / 2 := by
    simp only [ZMod.dft_apply, mul_neg, neg_neg, smul_eq_mul, saw_complex_expansion]
    simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← mul_div_assoc, ← Finset.sum_div]
    congr 1
    · simp only [mul_comm, one_mul]
    · simp only [mul_ite, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte, zero_mul,
        AddChar.map_zero_eq_one, one_mul]
  rw [hexpand, hsum, hweight]
  change -(p : ℂ) / (1-z) / (p : ℂ) - 0 / 2 + 1 / 2 = -(z+1) / (2 * (1-z))
  field_simp
  ring

/-- The real cotangent evaluated at the canonical residue angle. -/
noncomputable def residueCotangent (p : ℕ) (a : ZMod p) : ℝ :=
  Real.cot (Real.pi * (a.val : ℝ) / (p : ℝ))

/-- The Fourier transform of the independently defined rational sawtooth.
The identity includes the zero mode and modulus one. -/
theorem dft_residueSawtooth {p : ℕ} [NeZero p] (k : ZMod p) :
  ZMod.dft (fun a : ZMod p => (residueSawtooth p a : ℂ)) k =
  (I / 2) * (residueCotangent p k : ℂ) := by
  by_cases hk : k = 0
  · subst k
    rw [ZMod.dft_apply_zero]
    have hs := sum_residueSawtooth p
    have hs' : (∑ a : ZMod p, (residueSawtooth p a : ℂ))=0 := by exact_mod_cast hs
    rw [hs']
    simp [residueCotangent, Real.cot, Complex.cot]
  have hdf := dft_saw_neg_formula k hk
  rw [dft_saw_odd k] at hdf
  have hc : Complex.exp (2 * I * ((Real.pi * (k.val : ℝ) / (p : ℝ) : ℝ) : ℂ)) =
      ZMod.stdAddChar k := by
    rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
    push_cast
    congr 1
    ring
  rw [residueCotangent, Complex.ofReal_cot, Complex.cot_eq_exp_ratio, hc]
  have hz : 1-ZMod.stdAddChar k ≠ 0 := sub_ne_zero.mpr (char_ne_one hk).symm
  have hI : I ≠ 0 := Complex.I_ne_zero
  field_simp at hdf ⊢
  linear_combination -hdf

private lemma dft_product_saw {p : ℕ} [NeZero p] (u : (ZMod p)ˣ) :
  (∑ k : ZMod p, ZMod.dft (fun a => (residueSawtooth p a : ℂ)) k *
    ZMod.dft (fun a => (residueSawtooth p a : ℂ)) (u.val * k)) =
  -(p : ℂ) * ∑ k : ZMod p, (residueSawtooth p k : ℂ) * (residueSawtooth p (u.val * k) : ℂ) := by
  let f : ZMod p → ℂ := fun a => (residueSawtooth p a : ℂ)
  have hinv : (∑ k, f k * f (u⁻¹.val * k)) = ∑ k, f k * f (u.val * k) := by
    calc
      _ = ∑ k, f (u.val * k) * f (u⁻¹.val * (u.val * k)) := (Equiv.sum_comp u.mulLeft _).symm
      _ = _ := by
        apply sum_congr rfl
        intro k hk
        simp only [← mul_assoc, Units.inv_mul, one_mul]
        ring
  calc
    _ = ∑ k, f k * ZMod.dft (fun j => ZMod.dft f (u.val * j)) k := dft_pair f _
    _ = ∑ k, -(p : ℂ) * (f k * f (u⁻¹.val * k)) := by
      apply sum_congr rfl
      intro k hk
      rw [ZMod.dft_comp_unitMul, ZMod.dft_dft]
      simp only [smul_eq_mul, f, residueSawtooth_neg, Rat.cast_neg]
      ring
    _ = _ := by rw [← mul_sum, hinv]

/-- The cotangent identity for a unit of the canonical residue ring. -/
theorem cotangent_sum_unit {p : ℕ} [NeZero p] (u : (ZMod p)ˣ) :
  (∑ k : ZMod p, residueCotangent p k * residueCotangent p (u.val * k)) =
  4 * (p : ℝ) * ((∑ k : ZMod p, residueSawtooth p k * residueSawtooth p (u.val * k) : ℚ) : ℝ) := by
  have h := dft_product_saw u
  simp_rw [dft_residueSawtooth] at h
  have hterm (a b : ℂ) : (I / 2 * a) * (I / 2 * b) = -(a * b) / 4 := by
    ring_nf
    simp only [Complex.I_sq]
    ring
  simp only [hterm, ← sum_div, sum_neg_distrib] at h
  apply Complex.ofReal_injective
  push_cast
  linear_combination -4 * h

/-- The zero residue contributes no term to the cotangent sum. -/
@[simp]
theorem residueCotangent_zero (p : ℕ) : residueCotangent p 0 = 0 := by
  simp [residueCotangent, Real.cot, Complex.cot]

/-- Residue-parameter form, before choosing an integer representative. -/
theorem cotangent_sum_residue (p : ℕ) [NeZero p] (q : ZMod p) (hq : IsUnit q) :
  (∑ k : ZMod p, residueCotangent p k * residueCotangent p (q * k)) =
  4 * (p : ℝ) * ((∑ k : ZMod p, residueSawtooth p k * residueSawtooth p (q * k) : ℚ) : ℝ) := by
  obtain ⟨u, rfl⟩ := hq
  exact cotangent_sum_unit u

/-- The classical Fourier--Dedekind identity in the residue-angle form used by
lens-space actions. The right side is the coercion of an exact rational sum. -/
theorem cotangent_sum (q : ℤ) (p : ℕ) [NeZero p] (hq : IsUnit (q : ZMod p)) :
  (∑ k : ZMod p, Real.cot (Real.pi * (k.val : ℝ) / (p : ℝ)) *
    Real.cot (Real.pi * (((q : ZMod p) * k).val : ℝ) / (p : ℝ))) =
  4 * (p : ℝ) * (dedekindSumRat q p : ℝ) := by
  rw [dedekindSumRat_eq_sum]
  exact cotangent_sum_residue p (q : ZMod p) hq
end DedekindSum
