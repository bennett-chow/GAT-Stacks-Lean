/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
/-! # Necessary absolute-error bounds for probability time averages

These scalar and finite-family inequalities retain actual spatial and time
integrability and require probability mass only on the physical interval.
-/
set_option autoImplicit false
noncomputable section
namespace MeasureTheory
open Set
/-- A scalar entry of a probability-weighted time average cannot deviate more
than its actual averaged absolute error. Integrability remains explicit. -/
theorem abs_probability_time_average_sub_le {Ω : Type*} [MeasurableSpace Ω]
    (ν : ℝ → Measure Ω) (f : ℝ → Ω → ℝ) {s t : ℝ} (hst : s < t) (c : ℝ)
    (hprob : ∀ r ∈ Icc s t, IsProbabilityMeasure (ν r))
    (hspace : ∀ r ∈ Icc s t, Integrable (f r) (ν r))
    (htime : IntervalIntegrable (fun r => ∫ y, f r y ∂ν r) volume s t)
    (habstime : IntervalIntegrable (fun r => ∫ y, |f r y - c| ∂ν r) volume s t) :
    |(1/(t-s)) * (∫ r in s..t, ∫ y, f r y ∂ν r) - c| ≤
      (1/(t-s)) * ∫ r in s..t, ∫ y, |f r y - c| ∂ν r := by
  have hi := htime.sub (intervalIntegrable_const (c := c))
  have he (r : ℝ) (hr : r ∈ Icc s t) :
      (∫ y, f r y ∂ν r) - c = ∫ y, (f r y - c) ∂ν r := by
    let := hprob r hr
    rw [integral_sub (hspace r hr) (integrable_const c)]
    simp
  have htri : |∫ r in s..t, (∫ y, f r y ∂ν r) - c| ≤
      ∫ r in s..t, ∫ y, |f r y - c| ∂ν r := by
    apply (intervalIntegral.abs_integral_le_integral_abs hst.le).trans
    apply intervalIntegral.integral_mono_on hst.le hi.abs habstime
    intro r hr
    rw [he r hr]
    exact abs_integral_le_integral_abs
  have hn : t-s ≠ 0 := (sub_pos.mpr hst).ne'
  have heq : (1/(t-s)) * (∫ r in s..t, ∫ y, f r y ∂ν r) - c =
      (1/(t-s)) * (∫ r in s..t, (∫ y, f r y ∂ν r) - c) := by
    rw [intervalIntegral.integral_sub htime (intervalIntegrable_const),
      intervalIntegral.integral_const]
    simp only [smul_eq_mul]
    field_simp
  rw [heq, abs_mul, abs_of_pos (one_div_pos.mpr (sub_pos.mpr hst))]
  exact mul_le_mul_of_nonneg_left htri (one_div_nonneg.mpr (sub_pos.mpr hst).le)
end MeasureTheory
namespace MeasureTheory
open Set
/-- Finite families of entries obey the same necessary absolute-error bound.
Both spatial and time absolute integrability are retained in the hypotheses. -/
theorem finset_abs_probability_time_average_sub_le {Ω ι : Type*} [MeasurableSpace Ω]
    (ν : ℝ → Measure Ω) (S : Finset ι) (f : ι → ℝ → Ω → ℝ)
    {s t : ℝ} (hst : s < t) (c : ι → ℝ)
    (hprob : ∀ r ∈ Icc s t, IsProbabilityMeasure (ν r))
    (hspace : ∀ i ∈ S, ∀ r ∈ Icc s t, Integrable (f i r) (ν r))
    (habsspace : ∀ i ∈ S, ∀ r ∈ Icc s t,
      Integrable (fun y => |f i r y - c i|) (ν r))
    (htime : ∀ i ∈ S, IntervalIntegrable (fun r => ∫ y, f i r y ∂ν r) volume s t)
    (habstime : ∀ i ∈ S,
      IntervalIntegrable (fun r => ∫ y, |f i r y - c i| ∂ν r) volume s t) :
    (∑ i ∈ S, |(1/(t-s)) * (∫ r in s..t, ∫ y, f i r y ∂ν r) - c i|) ≤
      (1/(t-s)) * ∫ r in s..t, ∫ y, ∑ i ∈ S, |f i r y - c i| ∂ν r := by
  have he (r : ℝ) (hr : r ∈ Icc s t) :
      (∫ y, ∑ i ∈ S, |f i r y - c i| ∂ν r) =
        ∑ i ∈ S, ∫ y, |f i r y - c i| ∂ν r :=
    integral_finsetSum S (fun i hi => habsspace i hi r hr)
  rw [intervalIntegral.integral_congr (fun r hr => he r (by
    rw [uIcc_of_le hst.le] at hr; exact hr)),
    intervalIntegral.integral_finsetSum habstime, Finset.mul_sum]
  exact Finset.sum_le_sum (fun i hi => abs_probability_time_average_sub_le
    ν (f i) hst (c i) hprob (hspace i hi) (htime i hi) (habstime i hi))
end MeasureTheory
