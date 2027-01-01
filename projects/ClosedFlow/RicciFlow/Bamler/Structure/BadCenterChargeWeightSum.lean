/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Summability of dyadic Gaussian charge weights

The dyadic Gaussian weight `exp (-κ (2 ^ j L₀) ^ 2)` (with weight `1` at
`j = 0`) times the polynomial factor `(2 ^ j L₀) ^ p` has uniformly bounded
partial sums. Pure real analysis.
-/

set_option autoImplicit false
noncomputable section

namespace RicciFlow.Bamler.Structure

/-- Dyadic Gaussian weight: `1` at `j = 0`, and `exp (-κ (2 ^ j L₀) ^ 2)`
at index `j + 1`. -/
def dyadicGaussianWeight (κ L₀ : ℝ) : ℕ → ℝ
  | 0 => 1
  | j + 1 => Real.exp (-κ * (2 ^ j * L₀) ^ 2)

theorem dyadicGaussianWeight_nonneg (κ L₀ : ℝ) (j : ℕ) :
    0 ≤ dyadicGaussianWeight κ L₀ j := by
  cases j with
  | zero => simp [dyadicGaussianWeight]
  | succ j => exact (Real.exp_pos _).le

theorem dyadicGaussianWeight_le_one {κ : ℝ} (hκ : 0 ≤ κ) (L₀ : ℝ) (j : ℕ) :
    dyadicGaussianWeight κ L₀ j ≤ 1 := by
  cases j with
  | zero => simp [dyadicGaussianWeight]
  | succ j =>
    simp only [dyadicGaussianWeight]
    have : 0 ≤ κ * (2 ^ j * L₀) ^ 2 := mul_nonneg hκ (sq_nonneg _)
    calc Real.exp (-κ * (2 ^ j * L₀) ^ 2) ≤ Real.exp 0 :=
          Real.exp_le_exp.mpr (by linarith)
      _ = 1 := Real.exp_zero

/-- For `y ≥ 1`, `y ^ p * exp (-κ y ^ 2) * y ≤ n! / κ ^ n` with
`n = ⌈p⌉₊ + 1`. -/
theorem rpow_mul_exp_neg_sq_mul_le {κ p y : ℝ} (hκ : 0 < κ)
    (hy : 1 ≤ y) :
    y ^ p * Real.exp (-κ * y ^ 2) * y ≤
      ((⌈p⌉₊ + 1).factorial : ℝ) / κ ^ (⌈p⌉₊ + 1) := by
  set n := ⌈p⌉₊ + 1
  have hy0 : 0 < y := lt_of_lt_of_le one_pos hy
  have h1 : y ^ p ≤ y ^ (⌈p⌉₊ : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hy (Nat.le_ceil p)
  rw [Real.rpow_natCast] at h1
  have h2 : y ^ p * y ≤ y ^ n := by
    calc y ^ p * y ≤ y ^ ⌈p⌉₊ * y := mul_le_mul_of_nonneg_right h1 hy0.le
      _ = y ^ n := by rw [pow_succ]
  have h3 : y ^ n ≤ (y ^ 2) ^ n := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ hy (by omega)
  have hexp : (κ * y ^ 2) ^ n / (n.factorial : ℝ) ≤ Real.exp (κ * y ^ 2) :=
    Real.pow_div_factorial_le_exp _ (by positivity) n
  have hfac : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hκn : 0 < κ ^ n := pow_pos hκ n
  have hE : 0 < Real.exp (κ * y ^ 2) := Real.exp_pos _
  have hneg : Real.exp (-κ * y ^ 2) = (Real.exp (κ * y ^ 2))⁻¹ := by
    rw [← Real.exp_neg]; ring_nf
  rw [hneg, mul_pow] at *
  rw [div_le_iff₀ hfac] at hexp
  rw [le_div_iff₀ hκn]
  have hyp : 0 ≤ y ^ p := (Real.rpow_pos_of_pos hy0 p).le
  calc y ^ p * (Real.exp (κ * y ^ 2))⁻¹ * y * κ ^ n
      = (y ^ p * y) * κ ^ n * (Real.exp (κ * y ^ 2))⁻¹ := by ring
    _ ≤ (y ^ 2) ^ n * κ ^ n * (Real.exp (κ * y ^ 2))⁻¹ := by
        gcongr; exact h2.trans h3
    _ ≤ Real.exp (κ * y ^ 2) * n.factorial * (Real.exp (κ * y ^ 2))⁻¹ := by
        exact mul_le_mul_of_nonneg_right (by rw [mul_comm]; exact hexp)
          (inv_nonneg.mpr hE.le)
    _ = n.factorial := by field_simp

theorem exists_dyadicGaussianWeight_sum_bound {κ L₀ p : ℝ} (hκ : 0 < κ)
    (hL₀ : 1 ≤ L₀) :
    ∃ S : ℝ, 0 < S ∧ ∀ N : ℕ,
      ∑ j ∈ Finset.range N, dyadicGaussianWeight κ L₀ j * (2 ^ j * L₀) ^ p ≤ S := by
  set C : ℝ := ((⌈p⌉₊ + 1).factorial : ℝ) / κ ^ (⌈p⌉₊ + 1)
  have hC : 0 ≤ C := by positivity
  have hL0 : 0 < L₀ := lt_of_lt_of_le one_pos hL₀
  have hterm : ∀ j : ℕ, dyadicGaussianWeight κ L₀ (j + 1) * (2 ^ (j + 1) * L₀) ^ p ≤
      2 ^ p * C * (1 / 2) ^ j := by
    intro j
    set y : ℝ := 2 ^ j * L₀
    have h2j : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    have hy : 1 ≤ y := by nlinarith
    have hy0 : 0 < y := lt_of_lt_of_le one_pos hy
    have hmain := rpow_mul_exp_neg_sq_mul_le (p := p) hκ hy
    have hsplit : (2 ^ (j + 1) * L₀ : ℝ) ^ p = 2 ^ p * y ^ p := by
      rw [show (2 ^ (j + 1) * L₀ : ℝ) = 2 * y by simp only [y]; ring]
      exact Real.mul_rpow (by norm_num) hy0.le
    simp only [dyadicGaussianWeight]
    rw [hsplit]
    have hyinv : 1 / y ≤ (1 / 2) ^ j := by
      rw [one_div_pow, one_div_le_one_div (by positivity) (by positivity)]
      simp only [y]; nlinarith
    have h2p : 0 < (2 : ℝ) ^ p := Real.rpow_pos_of_pos (by norm_num) p
    have hq : y ^ p * Real.exp (-κ * y ^ 2) ≤ C * (1 / y) := by
      rw [mul_one_div, le_div_iff₀ hy0]; exact hmain
    calc Real.exp (-κ * y ^ 2) * (2 ^ p * y ^ p)
        = 2 ^ p * (y ^ p * Real.exp (-κ * y ^ 2)) := by ring
      _ ≤ 2 ^ p * (C * (1 / y)) := by gcongr
      _ ≤ 2 ^ p * (C * (1 / 2) ^ j) := by gcongr
      _ = 2 ^ p * C * (1 / 2) ^ j := by ring
  refine ⟨L₀ ^ p + 2 ^ p * C * 2 + 1, by positivity, ?_⟩
  intro N
  cases N with
  | zero => simp only [Finset.range_zero, Finset.sum_empty]; positivity
  | succ N =>
    rw [Finset.sum_range_succ']
    have hgeo : ∑ i ∈ Finset.range N, (1 / 2 : ℝ) ^ i ≤ 2 := sum_geometric_two_le N
    have hsum : ∑ i ∈ Finset.range N,
        dyadicGaussianWeight κ L₀ (i + 1) * (2 ^ (i + 1) * L₀) ^ p ≤
        2 ^ p * C * 2 := by
      calc _ ≤ ∑ i ∈ Finset.range N, 2 ^ p * C * (1 / 2 : ℝ) ^ i :=
            Finset.sum_le_sum fun i _ => hterm i
        _ = 2 ^ p * C * ∑ i ∈ Finset.range N, (1 / 2 : ℝ) ^ i := by
            rw [Finset.mul_sum]
        _ ≤ 2 ^ p * C * 2 := by gcongr
    simp only [dyadicGaussianWeight, pow_zero, one_mul] at hsum ⊢
    linarith

end RicciFlow.Bamler.Structure
