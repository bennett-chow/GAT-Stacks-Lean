/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! # Logarithmic moments between two power moments

The left exponent can be zero for entropy, since the density itself
weights the integral. To integrate the unweighted logarithm, one needs
control near zero as well.
-/

open Filter

namespace Real

/-- Use one term of the exponential series at a rescaled argument. -/
theorem power_scaled_exp {d y : ℝ} (hd : 0 < d) (hy : 0 ≤ y) (k : ℕ) :
    y ^ k ≤ (k.factorial : ℝ) / d ^ k * exp (d * y) := by
  have h := (div_le_iff₀ (by positivity : 0 < (k.factorial : ℝ))).mp
    (pow_div_factorial_le_exp (d * y) (mul_nonneg hd.le hy) k)
  rw [mul_pow] at h
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < d ^ k)]
  simpa only [mul_comm] using h

/-- A logarithmic moment at an interior exponent is controlled by
the two endpoint powers, with constants independent of the density. -/
theorem log_moment_between {a b c x : ℝ} (ha : a < c) (hb : c < b) (hx : 0 < x) (k : ℕ) :
    x ^ c * |log x| ^ k ≤
      (k.factorial : ℝ) / (c - a) ^ k * x ^ a +
      (k.factorial : ℝ) / (b - c) ^ k * x ^ b := by
  have lo := sub_pos.mpr ha
  have hi := sub_pos.mpr hb
  rcases le_total x 1 with h | h
  · apply le_add_of_le_of_nonneg _ (by positivity)
    rw [abs_of_nonpos (log_nonpos hx.le h)]
    refine (mul_le_mul_of_nonneg_left (power_scaled_exp lo
      (neg_nonneg.mpr (log_nonpos hx.le h)) k) (rpow_nonneg hx.le c)).trans_eq ?_
    rw [mul_left_comm, rpow_def_of_pos hx c, ← exp_add, rpow_def_of_pos hx a]
    ring_nf
  · apply le_add_of_nonneg_of_le (by positivity)
    rw [abs_of_nonneg (log_nonneg h)]
    refine (mul_le_mul_of_nonneg_left (power_scaled_exp hi
      (log_nonneg h) k) (rpow_nonneg hx.le c)).trans_eq ?_
    rw [mul_left_comm, rpow_def_of_pos hx c, ← exp_add, rpow_def_of_pos hx b]
    ring_nf

end Real

namespace MeasureTheory

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ}

/-- Integrate the two-sided estimate without assuming either a
positive lower bound or a finite upper bound for the density. -/
theorem integrable_log_moment_between {a b c : ℝ} (ha : a < c) (hb : c < b)
    (hf : Measurable f) (hp : ∀ᵐ x ∂μ, 0 < f x)
    (ia : Integrable (fun x => f x ^ a) μ) (ib : Integrable (fun x => f x ^ b) μ) (k : ℕ) :
    Integrable (fun x => f x ^ c * |Real.log (f x)| ^ k) μ := by
  refine ((ia.const_mul ((k.factorial : ℝ) / (c - a) ^ k)).add
    (ib.const_mul ((k.factorial : ℝ) / (b - c) ^ k))).mono' ?_ ?_
  · exact ((hf.pow_const _).mul
      ((continuous_abs.measurable.comp hf.log).pow_const k)).aestronglyMeasurable
  filter_upwards [hp] with x hx
  rw [Real.norm_of_nonneg (by positivity)]
  exact Real.log_moment_between ha hb hx k

/-- A superlinear power moment on a finite measure space gives all
integer entropy moments. No inverse moment is used here. -/
theorem integrable_entropy_moment [IsFiniteMeasure μ] {p : ℝ}
    (hp : 1 < p) (hf : Measurable f) (h : ∀ᵐ x ∂μ, 0 < f x)
    (hi : Integrable (fun x => f x ^ p) μ) (k : ℕ) :
    Integrable (fun x => f x * |Real.log (f x)| ^ k) μ := by
  have hzero : Integrable (fun x => f x ^ (0 : ℝ)) μ := by simp
  simpa only [Real.rpow_one] using
    integrable_log_moment_between zero_lt_one hp hf h hzero hi k

end MeasureTheory
