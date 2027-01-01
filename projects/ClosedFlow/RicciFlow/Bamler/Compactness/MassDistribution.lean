/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.Measure.ClosedBallMassQuantileContinuity

/-!
# Bamler's normalized mass-distribution function
-/

open MeasureTheory ProbabilityMeasure Set Function TopologicalSpace Filter Metric
open scoped ENNReal Topology

universe u

namespace Bamler.Compactness
/-- Bamler's normalized mass-distribution function at scale r: use radius epsilon*r,
exceptional mass epsilon, and thresholds capped at one. -/
noncomputable def massDistribution {X : Type u} [MetricSpace X] [MeasurableSpace X]
    (μ : ProbabilityMeasure X) (r ε : ℝ) : ℝ≥0∞ :=
  μ.closedBallMassQuantile (ε * r) (ENNReal.ofReal ε)
/-- The mass-distribution function is at most one. -/
theorem massDistribution_le_one
    {X : Type u} [MetricSpace X] [MeasurableSpace X]
    (μ : ProbabilityMeasure X) (r ε : ℝ) : massDistribution μ r ε ≤ 1 :=
  closedBallMassQuantile_le_one μ (ε*r) (ENNReal.ofReal ε)
/-- The normalized mass-distribution supremum is attained. -/
theorem massDistribution_attained
    {X : Type u} [MetricSpace X] [MeasurableSpace X]
    (μ : ProbabilityMeasure X) (r ε : ℝ) :
    (μ : Measure X) {x | (μ : Measure X) (closedBall x (ε*r)) <
      massDistribution μ r ε} ≤ ENNReal.ofReal ε :=
  measure_low_closedBallMassQuantile_le μ (ε*r) (ENNReal.ofReal ε)
/-- A threshold at most one is below the mass-distribution function exactly when
the direct closed-ball mass inequality holds. -/
theorem le_massDistribution_iff
    {X : Type u} [MetricSpace X] [MeasurableSpace X]
    (μ : ProbabilityMeasure X) (r ε : ℝ) {b : ℝ≥0∞} (hb : b ≤ 1) :
    b ≤ massDistribution μ r ε ↔
      (μ : Measure X) {x | (μ : Measure X) (closedBall x (ε*r)) < b} ≤ ENNReal.ofReal ε :=
  le_closedBallMassQuantile_iff μ (ε*r) (ENNReal.ofReal ε) hb
/-- At positive scale and positive epsilon the mass-distribution function is positive. -/
theorem massDistribution_pos
    {X : Type u} [MetricSpace X] [SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : ProbabilityMeasure X)
    {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) : 0 < massDistribution μ r ε :=
  closedBallMassQuantile_pos μ (mul_pos hε hr) (ENNReal.ofReal_pos.mpr hε)
/-- At nonnegative scale the mass-distribution function is nondecreasing. -/
theorem massDistribution_mono
    {X : Type u} [MetricSpace X] [MeasurableSpace X]
    (μ : ProbabilityMeasure X) {r : ℝ} (hr : 0 ≤ r) :
    Monotone (massDistribution μ r) :=
  monotone_scaled_closedBallMassQuantile μ hr
/-- The normalized mass-distribution function equals one at epsilon one. -/
theorem massDistribution_one
    {X : Type u} [MetricSpace X] [MeasurableSpace X]
    (μ : ProbabilityMeasure X) (r : ℝ) : massDistribution μ r 1 = 1 := by
  simpa only [massDistribution, one_mul, ENNReal.ofReal_one] using
    closedBallMassQuantile_one μ r
/-- The mass-distribution function is right-continuous in epsilon. -/
theorem massDistribution_rightContinuous
    {X : Type u} [MetricSpace X]
    [CompleteSpace X] [SeparableSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : ProbabilityMeasure X) {r : ℝ} (hr : 0 ≤ r) (ε : ℝ) :
    Tendsto (massDistribution μ r) (𝓝[≥] ε) (𝓝 (massDistribution μ r ε)) :=
  tendsto_scaled_closedBallMassQuantile_right μ hr ε
/-- The mass-distribution function is upper semicontinuous under weak convergence. -/
theorem limsup_massDistribution_le_of_tendsto
    {X : Type u} [MetricSpace X]
    [CompleteSpace X] [SeparableSpace X] [MeasurableSpace X] [BorelSpace X]
    {μs : ℕ → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    (hμ : Tendsto μs atTop (𝓝 μ)) (r ε : ℝ) :
    atTop.limsup (fun n => massDistribution (μs n) r ε) ≤ massDistribution μ r ε :=
  limsup_closedBallMassQuantile_le_of_tendsto hμ (ε*r) (ENNReal.ofReal ε)
end Bamler.Compactness
