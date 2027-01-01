/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Comparing entropy densities at two poles

These calculations apply to positive densities on a common measure space.
The likelihood ratios at an intermediate time and the smooth compactness
arguments are supplied in the text. The square root bound is the version
for two masses of the project's Hellinger estimate for a density ratio.
-/

noncomputable section

open MeasureTheory Real Filter

namespace RicciFlow.Bamler.InitialTrace

/-- The nonnegative remainder after subtracting the tangent to x log x. -/
def gap (a b : ℝ) : ℝ := a * (log a - log b) - a + b

/-- The coefficient left over when the larger of the two densities is selected. -/
def coeff (a b : ℝ) : ℝ := if b ≤ a then a - b else a * (log a - log b)

/-- Mean square cannot increase if the residual is orthogonal to the projection. -/
-- BEGIN READER projected_square
theorem projected_square {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {u v : Ω → ℝ} (hu : Integrable (fun y => u y ^ 2) μ)
    (hv : Integrable (fun y => v y ^ 2) μ)
    (hr : Integrable (fun y => (u y - v y) * v y) μ)
    (he : ∫ y, (u y - v y) * v y ∂μ = 0) :
    (∫ y, v y ^ 2 ∂μ) ≤ ∫ y, u y ^ 2 ∂μ := by
  have h : (∫ y, v y ^ 2 + 2 * ((u y - v y) * v y) ∂μ) ≤ ∫ y, u y ^ 2 ∂μ := by
    apply integral_mono (hv.add (hr.const_mul 2)) hu
    intro y
    dsimp
    nlinarith [sq_nonneg (u y - v y)]
  simpa only [integral_add hv (hr.const_mul 2), integral_const_mul, he, mul_zero,
    add_zero] using h
-- END READER projected_square

/-- A difference of square roots is controlled by the entropy gap. -/
-- BEGIN READER root_gap
theorem root_gap {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (√a - √b) ^ 2 ≤ gap a b := by
  have h := log_le_sub_one_of_pos (show 0 < √b / √a by positivity)
  rw [log_div (by positivity) (by positivity), log_sqrt hb.le, log_sqrt ha.le] at h
  have ht := mul_le_mul_of_nonneg_left h ha.le
  have hm : a * (√b / √a) = √a * √b := by
    rw [← mul_div_assoc, div_eq_iff (by positivity)]
    nlinarith [congrArg (fun t : ℝ => t * √b) (sq_sqrt ha.le)]
  rw [mul_sub a _ 1, hm] at ht
  unfold gap
  nlinarith [sq_sqrt ha.le, sq_sqrt hb.le]
-- END READER root_gap

/-- The reverse estimate uses the denominator b. -/
-- BEGIN READER gap_upper
theorem gap_upper {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    gap a b ≤ (a - b) ^ 2 / b := by
  have h := log_le_sub_one_of_pos (div_pos ha hb)
  rw [log_div ha.ne' hb.ne'] at h
  have h' := mul_le_mul_of_nonneg_left h ha.le
  unfold gap
  calc
    _ ≤ a * (a / b - 1) - a + b := by linarith
    _ = _ := by field_simp; ring
-- END READER gap_upper

/-- Use the new ratio on one part, the limiting ratio on the other. -/
-- BEGIN READER split_gap
theorem split_gap {a b f g : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hf : 0 < f) (hg : 0 < g) :
    gap (a * f) (b * g) = (if b ≤ a then f else g) * gap a b +
      coeff a b * (f - g) + a * gap f g := by
  unfold gap coeff
  rw [log_mul ha.ne' hf.ne', log_mul hb.ne' hg.ne']
  split <;> ring
-- END READER split_gap

/-- The cross term can be estimated in the first density only. -/
-- BEGIN READER coeff_bound
theorem coeff_bound {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    coeff a b ^ 2 ≤ 4 * a * gap a b := by
  have h₁ := sq_sqrt ha.le
  have h₂ := sq_sqrt hb.le
  have hk : |coeff a b| ≤ 2 * √a * |√a - √b| := by
    unfold coeff
    split
    next h =>
      rw [abs_of_nonneg (sub_nonneg.mpr h),
        abs_of_nonneg (sub_nonneg.mpr (sqrt_le_sqrt h))]
      nlinarith [sq_nonneg (√a - √b)]
    next h =>
      have hab := le_of_not_ge h
      rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos ha.le
        (sub_nonpos.mpr (log_le_log ha hab))),
        abs_of_nonpos (sub_nonpos.mpr (sqrt_le_sqrt hab))]
      have hr := root_gap ha hb
      unfold gap at hr
      nlinarith
  have hs := pow_le_pow_left₀ (abs_nonneg _) hk 2
  rw [sq_abs, mul_pow, sq_abs, mul_pow, h₁] at hs
  nlinarith [mul_le_mul_of_nonneg_left (root_gap ha hb) ha.le]
-- END READER coeff_bound
/-- Integrated cross error, including when one of the two integrals vanishes. -/
-- BEGIN READER integrated_cost
theorem integrated_cost {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {u v e : Ω → ℝ} (hu : Integrable u μ) (hv : Integrable v μ)
    (he : Integrable e μ) (hp : ∀ y, 0 ≤ u y ∧ 0 ≤ v y)
    (h : ∀ y, e y ^ 2 ≤ 4 * u y * v y) :
    (∫ y, |e y| ∂μ) ^ 2 ≤ 4 * (∫ y, u y ∂μ) * ∫ y, v y ∂μ := by
  have hall (t : ℝ) :
      0 ≤ (∫ y, u y ∂μ) * (t * t) + (-(∫ y, |e y| ∂μ)) * t + ∫ y, v y ∂μ := by
    have hpt (y : Ω) : t * |e y| ≤ t ^ 2 * u y + v y := by
      obtain ⟨hu', hv'⟩ := hp y
      have hs : (t * |e y|) ^ 2 ≤ (t ^ 2 * u y + v y) ^ 2 := by
        rw [mul_pow, sq_abs]
        nlinarith [sq_nonneg (t ^ 2 * u y - v y),
          mul_le_mul_of_nonneg_left (h y) (sq_nonneg t)]
      exact le_of_sq_le_sq hs (by positivity)
    have hi := integral_mono (he.abs.const_mul t)
      ((hu.const_mul (t ^ 2)).add hv) (show ∀ y, t * |e y| ≤ t ^ 2 * u y + v y from hpt)
    change (∫ y, t * |e y| ∂μ) ≤ ∫ y, t ^ 2 * u y + v y ∂μ at hi
    rw [integral_add (hu.const_mul (t ^ 2)) hv, integral_const_mul, integral_const_mul] at hi
    linarith
  have hd := discrim_le_zero hall
  unfold discrim at hd
  linarith
-- END READER integrated_cost

/-- The logarithmic test at the reference pole uses the same error coefficient. -/
-- BEGIN READER absolute_log
theorem absolute_log {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a * |log a - log b| ≤ gap a b + |coeff a b| := by
  have hp := (sq_nonneg _).trans (root_gap ha hb)
  unfold coeff
  split
  next h =>
    rw [abs_of_nonneg (sub_nonneg.mpr (log_le_log hb h)),
      abs_of_nonneg (sub_nonneg.mpr h)]
    unfold gap
    linarith
  next =>
    rw [abs_mul, abs_of_pos ha]
    linarith
-- END READER absolute_log

/-- A pointwise ratio interval passes to any common measure of initial data. -/
-- BEGIN READER trace_interval
theorem trace_interval {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {k l : Ω → ℝ} {a b : ℝ} (hk : Integrable k μ) (hl : Integrable l μ)
    (hp : ∀ y, 0 < l y) (h : ∀ y, k y / l y ∈ Set.Icc a b) :
    (∫ y, k y ∂μ) ∈ Set.Icc (a * ∫ y, l y ∂μ) (b * ∫ y, l y ∂μ) := by
  constructor
  · rw [← integral_const_mul]
    exact integral_mono (hl.const_mul _) hk fun y => (le_div_iff₀ (hp y)).mp (h y).1
  · rw [← integral_const_mul]
    exact integral_mono hk (hl.const_mul _) fun y => (div_le_iff₀ (hp y)).mp (h y).2
-- END READER trace_interval

end RicciFlow.Bamler.InitialTrace
