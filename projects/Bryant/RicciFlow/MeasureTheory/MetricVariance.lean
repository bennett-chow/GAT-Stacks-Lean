/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# Metric variance and concentration

The metric variance of two measures is the integral of squared distance against
their independent product. We use a nonnegative extended integral so that infinite
second moments retain their mathematical meaning.

For probability measures this is Bamler's variance in arXiv:2008.07093v3,
Section 3, source label `Def_Variance`. It is different from the variance of a
real random variable. The ball estimates supply the measure-theoretic argument
for `Prop_nu_ball_bound`; the geometric heat-kernel variance estimate is separate.
-/

open scoped ENNReal

namespace MeasureTheory

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]

/-- The integral of squared distance between independent samples from two measures.
On probability measures, this is Bamler's metric variance. -/
noncomputable def metricVariance (μ ν : Measure X) : ℝ≥0∞ :=
  ∫⁻ x, ∫⁻ y, edist x y ^ 2 ∂ν ∂μ

variable [BorelSpace X]

/-- Variance from a point mass is the second moment about that point. -/
@[simp] theorem metricVariance_dirac_left (z : X) (μ : Measure X) :
    metricVariance (Measure.dirac z) μ = ∫⁻ y, edist z y ^ 2 ∂μ := by
  simp [metricVariance]

/-- Variance to a point mass is the second moment about that point. -/
@[simp] theorem metricVariance_dirac_right (μ : Measure X) (z : X) :
    metricVariance μ (Measure.dirac z) = ∫⁻ x, edist x z ^ 2 ∂μ := by
  simp [metricVariance]

/-- Two point masses have variance equal to squared distance. -/
theorem metricVariance_dirac_dirac (x y : X) :
    metricVariance (Measure.dirac x) (Measure.dirac y) = edist x y ^ 2 := by
  simp

/-- Tonelli's theorem makes metric variance symmetric, even for infinite moments. -/
theorem metricVariance_comm [SecondCountableTopology X] (μ ν : Measure X)
    [SFinite μ] [SFinite ν] : metricVariance μ ν = metricVariance ν μ := by
  unfold metricVariance
  rw [lintegral_lintegral_swap (measurable_edist.pow_const 2).aemeasurable]
  simp only [edist_comm]

/-- The mass outside an open ball is bounded by the centered second moment
divided by the squared radius. The radius must be positive. -/
theorem measure_compl_ball_le_metricVariance_div (μ : Measure X) (z : X)
    {r : ℝ} (hr : 0 < r) :
    μ (Metric.ball z r)ᶜ ≤ metricVariance (Measure.dirac z) μ / ENNReal.ofReal r ^ 2 := by
  rw [metricVariance_dirac_left]
  refine (measure_mono ?_).trans (meas_ge_le_lintegral_div
    (measurable_edist_right.pow_const 2).aemeasurable
    (pow_ne_zero 2 (ne_of_gt (ENNReal.ofReal_pos.mpr hr)))
    (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))
  intro x hx
  have hx' : r ≤ dist z x := by
    simpa only [Set.mem_compl_iff, Metric.mem_ball, not_lt, dist_comm] using hx
  change ENNReal.ofReal r ^ 2 ≤ edist z x ^ 2
  simpa only [edist_dist] using pow_le_pow_left' (ENNReal.ofReal_le_ofReal hx') 2

/-- A centered second-moment bound gives a lower bound on the probability of a ball.
Subtraction in `ℝ≥0∞` is truncated at zero, so the statement also covers `q ≥ 1`. -/
theorem one_sub_le_measure_ball_of_metricVariance_le (μ : Measure X)
    [IsProbabilityMeasure μ] (z : X) {r : ℝ} (hr : 0 < r) {q : ℝ≥0∞}
    (h : metricVariance (Measure.dirac z) μ ≤ q * ENNReal.ofReal r ^ 2) :
    1 - q ≤ μ (Metric.ball z r) := by
  have hr0 : ENNReal.ofReal r ^ 2 ≠ 0 :=
    pow_ne_zero 2 (ne_of_gt (ENNReal.ofReal_pos.mpr hr))
  have hrinf : ENNReal.ofReal r ^ 2 ≠ ∞ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have htail : μ (Metric.ball z r)ᶜ ≤ q := by
    apply (measure_compl_ball_le_metricVariance_div μ z hr).trans
    exact (ENNReal.div_le_div_right h _).trans_eq (ENNReal.mul_div_cancel_right hr0 hrinf)
  apply tsub_le_iff_right.mpr
  calc
    1 = μ (Metric.ball z r) + μ (Metric.ball z r)ᶜ := by
      simpa using (measure_add_measure_compl (μ := μ) measurableSet_ball).symm
    _ ≤ μ (Metric.ball z r) + q := add_le_add le_rfl htail

end MeasureTheory
