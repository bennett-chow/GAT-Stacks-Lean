/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.FieldSimp

/-!
# Covariance and the mean on a measurable set

Cauchy–Schwarz bounds covariance by the product of variances. Applying it to
an indicator gives a bound for the change in mean after conditioning on a set.
The squared form includes sets of probability zero and one. The quotient form
requires strictly positive probability.

These general measure-theoretic facts support the conditional-entropy volume
estimate in the Bamler entropy revision, node `ER-MEASURE-conditional-mean`.
They do not assert the geometric heat-kernel or entropy estimates used there.
-/

open MeasureTheory
open scoped ENNReal RealInnerProductSpace

namespace ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private lemma inner_toLp_eq_integral_mul {f g : Ω → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    inner ℝ (hf.toLp f) (hg.toLp g) = ∫ x, f x * g x ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
  simp [hx, hy, mul_comm]

private lemma integral_mul_sq_le {f g : Ω → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ x, f x * g x ∂μ) ^ 2 ≤ (∫ x, f x ^ 2 ∂μ) * (∫ x, g x ^ 2 ∂μ) := by
  have h := inner_mul_inner_self_le (𝕜 := ℝ) (hf.toLp f) (hg.toLp g)
  simp only [inner_toLp_eq_integral_mul, RCLike.re_to_real, Real.norm_eq_abs,
    mul_comm (g _) (f _), ← pow_two, sq_abs] at h
  exact h

/-- The squared covariance of two square-integrable real functions is at most
the product of their variances. Finiteness of the measure makes their centered
functions square-integrable; normalization to a probability is not needed. -/
theorem covariance_sq_le_variance_mul_variance [IsFiniteMeasure μ]
    {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    covariance f g μ ^ 2 ≤ variance f μ * variance g μ := by
  rw [covariance, variance_eq_integral hf.aemeasurable, variance_eq_integral hg.aemeasurable]
  exact integral_mul_sq_le (hf.sub (memLp_const _)) (hg.sub (memLp_const _))

/-- The variance of an indicator under a probability measure is `m * (1 - m)`. -/
theorem variance_indicator_one [IsProbabilityMeasure μ]
    {s : Set Ω} (hs : MeasurableSet s) :
    variance (s.indicator (fun _ ↦ (1 : ℝ))) μ = μ.real s * (1 - μ.real s) := by
  rw [variance_eq_sub ((memLp_const (1 : ℝ)).indicator hs)]
  have hpow : (s.indicator (fun _ ↦ (1 : ℝ))) ^ 2 =
      s.indicator (fun _ ↦ (1 : ℝ)) := by
    ext x
    by_cases hx : x ∈ s <;> simp [hx]
  rw [hpow]
  simp [integral_indicator hs, pow_two, mul_sub]

/-- Centering the indicator improves the second-moment bound for a set integral.
This squared inequality includes probability-zero and probability-one sets. -/
theorem setIntegral_sub_mul_integral_sq_le [IsProbabilityMeasure μ]
    {f : Ω → ℝ} (hf : MemLp f 2 μ) {s : Set Ω} (hs : MeasurableSet s) :
    ((∫ x in s, f x ∂μ) - μ.real s * (∫ x, f x ∂μ)) ^ 2 ≤
      μ.real s * (1 - μ.real s) * variance f μ := by
  have hind : MemLp (s.indicator (fun _ ↦ (1 : ℝ))) 2 μ :=
    (memLp_const (1 : ℝ)).indicator hs
  have h := covariance_sq_le_variance_mul_variance hf hind
  rw [variance_indicator_one hs, covariance_eq_sub hf hind] at h
  have hmul : f * s.indicator (fun _ ↦ (1 : ℝ)) = s.indicator f := by
    ext x
    by_cases hx : x ∈ s <;> simp [hx]
  rw [hmul] at h
  simpa [integral_indicator hs, mul_comm] using h

/-- Conditioning a square-integrable real function on a set of probability `m > 0`
changes its mean by at most `sqrt ((1 - m) / m * variance f μ)`. -/
theorem abs_setIntegral_div_sub_integral_le_sqrt_variance [IsProbabilityMeasure μ]
    {f : Ω → ℝ} (hf : MemLp f 2 μ) {s : Set Ω} (hs : MeasurableSet s)
    (hm : 0 < μ.real s) :
    |(∫ x in s, f x ∂μ) / μ.real s - ∫ x, f x ∂μ| ≤
      Real.sqrt ((1 - μ.real s) / μ.real s * variance f μ) := by
  apply Real.abs_le_sqrt
  have h := setIntegral_sub_mul_integral_sq_le hf hs
  have hm0 : μ.real s ≠ 0 := ne_of_gt hm
  apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hm)).mp
  calc
    ((∫ x in s, f x ∂μ) / μ.real s - ∫ x, f x ∂μ) ^ 2 * μ.real s ^ 2 =
        ((∫ x in s, f x ∂μ) - μ.real s * (∫ x, f x ∂μ)) ^ 2 := by
      field_simp
    _ ≤ μ.real s * (1 - μ.real s) * variance f μ := h
    _ = ((1 - μ.real s) / μ.real s * variance f μ) * μ.real s ^ 2 := by
      field_simp

end ProbabilityTheory
