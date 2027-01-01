/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.Information.LogJensen
/-!
# Exponential Jensen and averaged power costs

Compact probability integrals, actual costs and a nonnegative pth root.
-/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace MeasureTheory
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [CompactSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
/-- Exponential Jensen for the actual compact probability integral. -/
theorem exp_integral_le_integral_exp_of_continuous (f : X → ℝ) (hf : Continuous f) :
    Real.exp (∫ x, f x ∂μ) ≤ ∫ x, Real.exp (f x) ∂μ := by
  have hi := (Real.continuous_exp.comp hf).integrable_of_hasCompactSupport
    (μ := μ) (HasCompactSupport.of_compactSpace _)
  have hZ : 0 < ∫ x, Real.exp (f x) ∂μ := by
    apply (integral_pos_iff_support_of_nonneg (fun x => (Real.exp_pos _).le) hi).mpr
    have hs : Function.support (fun x => Real.exp (f x)) = univ := by
      ext x
      simp only [Function.mem_support,ne_eq,Real.exp_ne_zero,not_false_eq_true,mem_univ]
    simp only [hs,measure_univ,zero_lt_one]
  have hh := integral_log_le_log_integral_of_positive (μ := μ)
    (fun x => Real.exp (f x)) (Real.continuous_exp.comp hf)
    (fun x => Real.exp_pos _)
  simp only [Real.log_exp] at hh
  simpa only [Real.exp_log hZ] using Real.exp_le_exp.mpr hh

/-- Averaging a pointwise exponential power cost yields the cost of its mean. -/
theorem averaged_power_cost {u p c : ℝ} (hu : 0 ≤ u) (hp : 0 < p)
    (v d : X → ℝ) (hv : Continuous v) (hd : Continuous d) (hv0 : ∀ x, 0 ≤ v x)
    (h : ∀ x, u ^ p ≤ v x * Real.exp (p * c * d x)) :
    u ≤ Real.exp (c*∫ x, d x ∂μ) * (∫ x, v x ∂μ) ^ (1/p) := by
  have hi := hv.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
  have hE : Continuous (fun x => Real.exp (-(p * c * d x))) :=
    Real.continuous_exp.comp (continuous_const.mul hd).neg
  have hj := exp_integral_le_integral_exp_of_continuous (μ := μ)
    (fun x => -(p * c * d x)) (continuous_const.mul hd).neg
  rw [integral_neg,integral_const_mul] at hj
  have hpoint (x : X) : u ^ p * Real.exp (-(p * c * d x)) ≤ v x := by
    have hh := mul_le_mul_of_nonneg_right (h x) (Real.exp_pos (-(p * c * d x))).le
    rw [mul_assoc (v x),← Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one] at hh
    exact hh
  have hh := integral_mono
    ((hE.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).const_mul (u ^ p))
    hi hpoint
  rw [integral_const_mul] at hh
  have hb := (mul_le_mul_of_nonneg_left hj (Real.rpow_nonneg hu p)).trans hh
  have hpw : u ^ p ≤ Real.exp (p * c*∫ x, d x ∂μ) * ∫ x, v x ∂μ := by
    have hmul := mul_le_mul_of_nonneg_right hb (Real.exp_pos (p * c*∫ x, d x ∂μ)).le
    rw [mul_assoc (u ^ p),← Real.exp_add,neg_add_cancel,Real.exp_zero,mul_one] at hmul
    simpa only [mul_comm] using hmul
  have hV : 0 ≤ ∫ x, v x ∂μ := integral_nonneg hv0
  have hr := Real.rpow_le_rpow (Real.rpow_nonneg hu p) hpw (one_div_nonneg.mpr hp.le)
  rw [← Real.rpow_mul hu,mul_one_div_cancel hp.ne',Real.rpow_one,
    Real.mul_rpow (Real.exp_pos _).le hV,Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp] at hr
  convert hr using 1
  congr 2
  field_simp
end MeasureTheory
