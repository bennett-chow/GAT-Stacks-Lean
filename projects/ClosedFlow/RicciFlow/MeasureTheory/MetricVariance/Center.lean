/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.MetricVariance.Moments
import Mathlib.MeasureTheory.Integral.Average

/-!
# A center whose second moment is no larger than self-variance

The centered second moment averages to the independent-pair variance. A point
with value at most this average may also be chosen in any set of full measure.
-/

open scoped ENNReal

namespace MeasureTheory
/-- Some center has second moment at most the self-variance. Infinite variance
is allowed. -/
theorem exists_metricVariance_dirac_le
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] (μ : Measure X) [IsProbabilityMeasure μ] :
    ∃ x, metricVariance (Measure.dirac x) μ ≤ metricVariance μ μ := by
  obtain ⟨x, hx⟩ := exists_le_lintegral (μ := μ)
    (measurable_metricVariance_dirac_left μ).aemeasurable
  refine ⟨x, ?_⟩
  have heq : (∫⁻ a, metricVariance (Measure.dirac a) μ ∂μ) = metricVariance μ μ := by
    simp only [metricVariance_dirac_left]
    rfl
  exact hx.trans_eq heq
/-- A center with the same bound can be chosen in any set of full measure. -/
theorem exists_mem_metricVariance_dirac_le
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] (μ : Measure X) [IsProbabilityMeasure μ]
    {S : Set X} (hS : μ Sᶜ = 0) :
    ∃ x ∈ S, metricVariance (Measure.dirac x) μ ≤ metricVariance μ μ := by
  obtain ⟨x, hxS, hx⟩ := exists_notMem_null_le_lintegral
    (measurable_metricVariance_dirac_left μ).aemeasurable hS
  refine ⟨x, by simpa using hxS, ?_⟩
  have heq : (∫⁻ a, metricVariance (Measure.dirac a) μ ∂μ) = metricVariance μ μ := by
    simp only [metricVariance_dirac_left]
    rfl
  exact hx.trans_eq heq
end MeasureTheory
