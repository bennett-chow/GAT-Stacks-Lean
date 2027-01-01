/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.MetricVarianceComparison
import Mathlib.MeasureTheory.Integral.Average

/-!
# Centers from actual second moments

Reusable probability and metric facts for ER-VAR-centers.
Canonical metric variance is finite on the bounded metric space.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal

namespace MeasureTheory
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [BoundedSpace X]

/-- Canonical variance from a point equals its actual second moment. -/
theorem metricVariance_dirac_toReal_eq_integral_sq (μ : ProbabilityMeasure X) (z : X) :
    (metricVariance (Measure.dirac z) (μ : Measure X)).toReal =
      ∫ y, dist z y ^ 2 ∂(μ : Measure X) := by
  have h := metricVariance_toReal_eq_integral_integral_sq (Measure.dirac z).toProbabilityMeasure μ
  simpa only [Measure.coe_toProbabilityMeasure,integral_dirac] using h

/-- Some centered second moment is no greater than the actual self-variance. -/
theorem exists_secondMoment_le_self_variance (μ : ProbabilityMeasure X) :
    ∃ z : X, (∫ y, dist z y ^ 2 ∂(μ : Measure X)) ≤
      (metricVariance (μ : Measure X) (μ : Measure X)).toReal := by
  have hi := (integrable_sq_dist_prod μ μ).integral_prod_left
  obtain ⟨z,hz⟩ := exists_le_integral hi
  exact ⟨z, by simpa only [metricVariance_toReal_eq_integral_integral_sq] using hz⟩

/-- The distance between two prospective centers is controlled by their two
actual centered second moments under the same probability. -/
theorem dist_le_sqrt_secondMoment_add (μ : ProbabilityMeasure X) (z w : X) :
    dist z w ≤ Real.sqrt (∫ y, dist z y ^ 2 ∂(μ : Measure X)) +
      Real.sqrt (∫ y, dist w y ^ 2 ∂(μ : Measure X)) := by
  have h := sqrt_metricVariance_triangle (Measure.dirac z).toProbabilityMeasure μ
    (Measure.dirac w).toProbabilityMeasure
  simp only [Measure.coe_toProbabilityMeasure] at h
  rw [metricVariance_comm (μ : Measure X) (Measure.dirac w),
    metricVariance_dirac_toReal_eq_integral_sq,metricVariance_dirac_toReal_eq_integral_sq,
    metricVariance_dirac_dirac,ENNReal.toReal_pow,edist_dist,
    ENNReal.toReal_ofReal dist_nonneg,Real.sqrt_sq_eq_abs,abs_of_nonneg dist_nonneg] at h
  exact h

/-- Two centers with the same second-moment budget have the usual diameter bound. -/
theorem dist_le_two_sqrt_of_secondMoment_le (μ : ProbabilityMeasure X) {C : ℝ} (z w : X)
    (hz : (∫ y, dist z y ^ 2 ∂(μ : Measure X)) ≤ C)
    (hw : (∫ y, dist w y ^ 2 ∂(μ : Measure X)) ≤ C) :
    dist z w ≤ 2 * Real.sqrt C := by
  have h := (dist_le_sqrt_secondMoment_add μ z w).trans
    (add_le_add (Real.sqrt_le_sqrt hz) (Real.sqrt_le_sqrt hw))
  linarith
end MeasureTheory
namespace MeasureTheory
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [BoundedSpace X]

/-- Real-valued Markov bound for the actual centered second moment. -/
theorem real_measure_compl_ball_le_secondMoment_div (μ : ProbabilityMeasure X) (z : X)
    {r : ℝ} (hr : 0 < r) :
    (μ : Measure X).real (Metric.ball z r)ᶜ ≤
      (∫ y, dist z y ^ 2 ∂(μ : Measure X)) / r ^ 2 := by
  have hv := metricVariance_ne_top (Measure.dirac z).toProbabilityMeasure μ
  simp only [Measure.coe_toProbabilityMeasure] at hv
  have hh := ENNReal.toReal_mono
    (ENNReal.div_ne_top hv (pow_ne_zero 2 (ENNReal.ofReal_pos.mpr hr).ne'))
    (measure_compl_ball_le_metricVariance_div (μ : Measure X) z hr)
  change ((μ : Measure X) (Metric.ball z r)ᶜ).toReal ≤ _
  simpa only [ENNReal.toReal_div,ENNReal.toReal_pow,ENNReal.toReal_ofReal hr.le,
    metricVariance_dirac_toReal_eq_integral_sq] using hh

/-- Positive second-moment budget gives the open-ball mass bound. The budget
and radius must be positive; this statement does not include zero-radius balls. -/
theorem one_sub_inv_le_real_measure_ball_of_secondMoment_le
    (μ : ProbabilityMeasure X) (z : X) {C A : ℝ} (hC : 0 < C) (hA : 0 < A)
    (hz : (∫ y, dist z y ^ 2 ∂(μ : Measure X)) ≤ C) :
    1 - A⁻¹ ≤ (μ : Measure X).real (Metric.ball z (Real.sqrt (A*C))) := by
  have hp := mul_pos hA hC
  have hh := real_measure_compl_ball_le_secondMoment_div μ z (Real.sqrt_pos.mpr hp)
  rw [Real.sq_sqrt hp.le] at hh
  have he : C / (A*C) = A⁻¹ := by field_simp
  have hh' := hh.trans ((div_le_div_of_nonneg_right hz hp.le).trans_eq he)
  rw [probReal_compl_eq_one_sub measurableSet_ball] at hh'
  linarith
end MeasureTheory
