/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.MetricVariance.Center
/-! # Centers chosen in a positive-mass set -/
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
universe u v
namespace MeasureTheory
/-- A point in any positive-mass set has centered variance bounded by the global average divided
by its mass. -/
theorem exists_mem_metricVariance_dirac_le_div
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] (μ : Measure X) [IsProbabilityMeasure μ]
    {S : Set X} (hS : μ S ≠ 0) :
    ∃ x ∈ S, metricVariance (Measure.dirac x) μ ≤ metricVariance μ μ / μ S := by
  obtain ⟨x, hxS, hx⟩ := exists_le_setLAverage hS (measure_ne_top μ S)
    (measurable_metricVariance_dirac_left μ).aemeasurable
  refine ⟨x, hxS, hx.trans ?_⟩
  rw [laverage_eq, Measure.restrict_apply_univ]
  apply ENNReal.div_le_div_right
  simpa only [metricVariance, lintegral_dirac] using
    (lintegral_mono' Measure.restrict_le_self le_rfl :
    (∫⁻ x in S, metricVariance (Measure.dirac x) μ ∂μ) ≤
      ∫⁻ x, metricVariance (Measure.dirac x) μ ∂μ)
end MeasureTheory
namespace MeasureTheory
/-- A set of probability at least one half contains a center with at most twice the self-variance.
-/
theorem exists_mem_metricVariance_dirac_le_two_mul
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] (μ : Measure X) [IsProbabilityMeasure μ]
    {S : Set X} (hS : (1 / 2 : ℝ≥0∞) ≤ μ S) :
    ∃ x ∈ S, metricVariance (Measure.dirac x) μ ≤ 2 * metricVariance μ μ := by
  obtain ⟨x, hxS, hx⟩ := exists_mem_metricVariance_dirac_le_div μ
    (ne_of_gt ((by norm_num : (0 : ℝ≥0∞) < 1 / 2).trans_le hS))
  refine ⟨x, hxS, hx.trans ?_⟩
  rw [div_eq_mul_inv, mul_comm (2 : ℝ≥0∞)]
  apply mul_le_mul le_rfl _ bot_le bot_le
  have h := ENNReal.inv_le_inv.mpr hS
  simpa using h
end MeasureTheory
