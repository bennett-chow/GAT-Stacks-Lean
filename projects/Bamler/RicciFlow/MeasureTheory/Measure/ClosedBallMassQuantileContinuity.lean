/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.Measure.ClosedBallMassQuantile
import RicciFlow.MeasureTheory.Measure.VariableClosedBall

/-!
# Semicontinuity and right continuity of closed-ball mass quantiles
-/

open MeasureTheory Set Function TopologicalSpace Filter Metric
open scoped ENNReal Topology

universe u v

namespace MeasureTheory.ProbabilityMeasure
/-- The normalized quantile is jointly upper semicontinuous in the weak probability,
radius, and permitted exceptional mass. -/
theorem upperSemicontinuous_closedBallMassQuantile
    {X : Type u} [MetricSpace X] [CompleteSpace X]
    [SeparableSpace X] [MeasurableSpace X] [BorelSpace X] :
    UpperSemicontinuous (fun p : (ProbabilityMeasure X × ℝ) × ℝ≥0∞ =>
      closedBallMassQuantile p.1.1 p.1.2 p.2) := by
  apply upperSemicontinuous_iff_isClosed_preimage.mpr
  intro b
  by_cases hb : b ≤ 1
  · have heq : (fun p : (ProbabilityMeasure X × ℝ) × ℝ≥0∞ =>
          closedBallMassQuantile p.1.1 p.1.2 p.2) ⁻¹' Ici b =
        {p : (ProbabilityMeasure X × ℝ) × ℝ≥0∞ |
          (p.1.1 : Measure X) {x | (p.1.1 : Measure X) (closedBall x p.1.2) < b} ≤ p.2} := by
      ext p
      exact le_closedBallMassQuantile_iff p.1.1 p.1.2 p.2 hb
    rw [heq]
    exact (lowerSemicontinuous_measure_low_closedBall_mass_variable b).isClosed_epigraph
  · have heq : (fun p : (ProbabilityMeasure X × ℝ) × ℝ≥0∞ =>
          closedBallMassQuantile p.1.1 p.1.2 p.2) ⁻¹' Ici b = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      exact hb (hp.trans (closedBallMassQuantile_le_one p.1.1 p.1.2 p.2))
    rw [heq]
    exact isClosed_empty
/-- The quantile with radius epsilon times r and exceptional mass epsilon is upper
semicontinuous in epsilon. -/
theorem upperSemicontinuous_scaled_closedBallMassQuantile
    {X : Type u} [MetricSpace X] [CompleteSpace X]
    [SeparableSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : ProbabilityMeasure X) (r : ℝ) :
    UpperSemicontinuous (fun ε : ℝ =>
      closedBallMassQuantile μ (ε*r) (ENNReal.ofReal ε)) := by
  exact upperSemicontinuous_closedBallMassQuantile.comp
    ((continuous_const.prodMk (continuous_id.mul_const r)).prodMk
      ENNReal.continuous_ofReal)
/-- At nonnegative scale, the scaled quantile is nondecreasing in epsilon. -/
theorem monotone_scaled_closedBallMassQuantile
    {X : Type u} [MetricSpace X]
    [MeasurableSpace X] (μ : ProbabilityMeasure X) {r : ℝ} (hr : 0 ≤ r) :
    Monotone (fun ε : ℝ => closedBallMassQuantile μ (ε*r) (ENNReal.ofReal ε)) := by
  intro ε δ h
  exact closedBallMassQuantile_mono μ (mul_le_mul_of_nonneg_right h hr)
    (ENNReal.ofReal_le_ofReal h)
/-- The normalized quantile is upper semicontinuous under weak convergence. -/
theorem upperSemicontinuous_closedBallMassQuantile_measure
    {X : Type u} [MetricSpace X] [CompleteSpace X]
    [SeparableSpace X] [MeasurableSpace X] [BorelSpace X] (r : ℝ) (ε : ℝ≥0∞) :
    UpperSemicontinuous (fun μ : ProbabilityMeasure X => closedBallMassQuantile μ r ε) := by
  apply upperSemicontinuous_iff_isClosed_preimage.mpr
  intro b
  by_cases hb : b ≤ 1
  · have heq : (fun μ : ProbabilityMeasure X => closedBallMassQuantile μ r ε) ⁻¹' Ici b =
        {μ : ProbabilityMeasure X |
          (μ : Measure X) {x | (μ : Measure X) (closedBall x r) < b} ≤ ε} := by
      ext μ
      exact le_closedBallMassQuantile_iff μ r ε hb
    rw [heq]
    exact isClosed_measure_low_closedBall_mass_le r b ε
  · have heq : (fun μ : ProbabilityMeasure X => closedBallMassQuantile μ r ε) ⁻¹' Ici b =
        ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro μ hμ
      exact hb (hμ.trans (closedBallMassQuantile_le_one μ r ε))
    rw [heq]
    exact isClosed_empty
/-- The quantile of a weak limit bounds the limsup of the approximating quantiles. -/
theorem limsup_closedBallMassQuantile_le_of_tendsto
    {X : Type u} [MetricSpace X] [CompleteSpace X]
    [SeparableSpace X] [MeasurableSpace X] [BorelSpace X]
    {μs : ℕ → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    (hμ : Tendsto μs atTop (𝓝 μ)) (r : ℝ) (ε : ℝ≥0∞) :
    atTop.limsup (fun n => closedBallMassQuantile (μs n) r ε) ≤
      closedBallMassQuantile μ r ε := by
  apply le_of_forall_gt_imp_ge_of_dense
  intro b hb
  exact limsup_le_of_le (h := (hμ.eventually
    (upperSemicontinuous_closedBallMassQuantile_measure r ε μ b hb)).mono
    (fun _ h => h.le))
/-- At nonnegative scale, the scaled quantile is right-continuous in epsilon. -/
theorem tendsto_scaled_closedBallMassQuantile_right
    {X : Type u}
    [MetricSpace X] [CompleteSpace X] [SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (μ : ProbabilityMeasure X) {r : ℝ} (hr : 0 ≤ r) (ε : ℝ) :
    Tendsto (fun δ : ℝ => closedBallMassQuantile μ (δ*r) (ENNReal.ofReal δ))
      (𝓝[≥] ε) (𝓝 (closedBallMassQuantile μ (ε*r) (ENNReal.ofReal ε))) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact hb.trans_le (monotone_scaled_closedBallMassQuantile μ hr hδ)
  · intro b hb
    exact nhdsWithin_le_nhds (upperSemicontinuous_scaled_closedBallMassQuantile μ r ε b hb)
end MeasureTheory.ProbabilityMeasure
