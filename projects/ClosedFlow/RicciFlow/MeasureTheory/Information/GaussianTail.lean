/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Probability.Moments.Basic
import Mathlib.Probability.Moments.Variance

/-!
# Gaussian tails from actual centered exponential moments

The optimized Chernoff bound includes thresholds at and below the mean.
A separate scalar lemma supplies the explicit epsilon loss for a center shift.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory
/-- The first moment is bounded by the square root of its second moment. -/
theorem integral_le_sqrt_integral_sq
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Ω → ℝ} (hX : AEStronglyMeasurable X μ)
    (hX2 : Integrable (fun u => X u ^ 2) μ) :
    (∫ u, X u ∂μ) ≤ Real.sqrt (∫ u, X u ^ 2 ∂μ) := by
  have hv := variance_nonneg X μ
  rw [variance_eq_sub ((memLp_two_iff_integrable_sq hX).mpr hX2)] at hv
  have hs := Real.sq_sqrt (integral_nonneg (fun u => sq_nonneg (X u)) (μ := μ))
  have hn := Real.sqrt_nonneg (∫ u, X u ^ 2 ∂μ)
  simp only [Pi.pow_apply] at hv
  nlinarith

/-- Optimize the actual Chernoff bound under a centered Gaussian MGF estimate.
Thresholds at or below the mean are covered by probability normalization. -/
theorem real_measure_ge_le_of_centered_mgf_bound
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → ℝ)
    (he : ∀ ℓ : ℝ, Integrable (fun u => Real.exp (ℓ * (X u - ∫ z, X z ∂μ))) μ)
    {c : ℝ} (hc : 0 < c)
    (hb : ∀ ℓ : ℝ, (∫ u, Real.exp (ℓ * (X u - ∫ z, X z ∂μ)) ∂μ) ≤
      Real.exp (c * ℓ ^ 2)) (r : ℝ) :
    μ.real {u | r ≤ X u} ≤
      Real.exp (-(max (r - ∫ z, X z ∂μ) 0) ^ 2 / (4*c)) := by
  let m := ∫ z, X z ∂μ
  by_cases hr : r ≤ m
  · rw [max_eq_right (sub_nonpos.mpr hr)]
    simpa only [zero_pow (by decide : 2 ≠ 0),neg_zero,zero_div,Real.exp_zero]
      using (measureReal_le_one (μ := μ) (s := {u | r ≤ X u}))
  · have hd : 0 < r-m := sub_pos.mpr (lt_of_not_ge hr)
    let ℓ := (r-m)/(2*c)
    have hℓ : 0 ≤ ℓ := (div_pos hd (mul_pos (by norm_num) hc)).le
    have hh := measure_ge_le_exp_mul_mgf (r-m) hℓ (he ℓ)
    have hs : {u | r-m ≤ X u-m} = {u | r ≤ X u} := by ext u; simp only [sub_le_sub_iff_right]
    rw [hs] at hh
    have hb' := mul_le_mul_of_nonneg_left (hb ℓ) (Real.exp_pos (-ℓ*(r-m))).le
    change _ ≤ Real.exp (-ℓ*(r-m)) * (∫ u, Real.exp (ℓ*(X u-m)) ∂μ) at hh
    apply (hh.trans hb').trans_eq
    rw [← Real.exp_add,max_eq_left hd.le]
    congr 1
    dsimp [ℓ,m]
    field_simp
    ring
end ProbabilityTheory
namespace ProbabilityTheory
/-- Absorb a nonnegative Gaussian center shift with the explicit epsilon loss. -/
theorem gaussian_shift_exponent_le {r d c ε : ℝ}
    (hr : 0 ≤ r) (hd : 0 ≤ d) (hc : 0 < c) (hε : 0 < ε) :
    r ^ 2 / ((4+ε)*c) - (max (r-d) 0) ^ 2 / (4*c) ≤ d ^ 2 / (ε*c) := by
  let q := max (r-d) 0
  have hq : 0 ≤ q := le_max_right _ _
  have hrq : r ≤ q+d := by dsimp [q]; linarith [le_max_left (r-d) 0]
  have hs : r^2 ≤ (q+d)^2 := (sq_le_sq₀ hr (add_nonneg hq hd)).mpr hrq
  have hp : 4*ε*r^2 ≤ (4+ε)*(ε*q^2+4*d^2) := by
    have hh := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 4*ε)
    nlinarith [sq_nonneg (ε*q-4*d)]
  have h4ε : 0 < 4+ε := by linarith
  apply (le_div_iff₀ (mul_pos hε hc)).mpr
  dsimp only [q] at hp
  field_simp
  nlinarith [mul_pos hc hc]

/-- A sharp shifted Gaussian tail implies its explicit unshifted epsilon bound. -/
theorem gaussian_shift_exp_le {r d c ε : ℝ}
    (hr : 0 ≤ r) (hd : 0 ≤ d) (hc : 0 < c) (hε : 0 < ε) :
    Real.exp (-(max (r-d) 0)^2/(4*c)) ≤
      Real.exp (d^2/(ε*c)) * Real.exp (-r^2/((4+ε)*c)) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h := gaussian_shift_exponent_le hr hd hc hε
  simp only [neg_div]
  linarith
end ProbabilityTheory
