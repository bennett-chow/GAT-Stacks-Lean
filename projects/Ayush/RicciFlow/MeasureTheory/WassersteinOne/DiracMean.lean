/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.WassersteinOne.MeanDistance
/-! # Integrated point-mass transport and independent mean distance -/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
universe u v
namespace MeasureTheory
/-- Transport from a varying point mass to a fixed probability is measurable. -/
theorem measurable_wassersteinOnePrimal_dirac_left
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] (ν : ProbabilityMeasure X) :
    Measurable (fun x => wassersteinOnePrimal (Measure.dirac x).toProbabilityMeasure ν) := by
  simp_rw [wassersteinOnePrimal_dirac]
  exact measurable_edist.lintegral_prod_right
/-- Averaging point-mass transport gives the independent mean distance, including infinite values.
-/
theorem lintegral_wassersteinOnePrimal_dirac_left
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] (μ : Measure X) (ν : ProbabilityMeasure X) :
    (∫⁻ x, wassersteinOnePrimal (Measure.dirac x).toProbabilityMeasure ν ∂μ) =
      metricMeanDistance μ (ν : Measure X) := by
  simp_rw [wassersteinOnePrimal_dirac]
  rfl
end MeasureTheory
namespace MeasureTheory
/-- A pointwise point-mass transport bound integrates to an independent mean-distance bound. -/
theorem lintegral_le_metricMeanDistance_add
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] (μ ν : ProbabilityMeasure X)
    (f : X → ℝ≥0∞) {E : ℝ≥0∞}
    (hf : ∀ x, f x ≤ wassersteinOnePrimal (Measure.dirac x).toProbabilityMeasure ν + E) :
    (∫⁻ x, f x ∂(μ : Measure X)) ≤ metricMeanDistance (μ : Measure X) ν + E := by
  calc
    _ ≤ ∫⁻ x, wassersteinOnePrimal (Measure.dirac x).toProbabilityMeasure ν + E
        ∂(μ : Measure X) := lintegral_mono hf
    _ = _ := by
      rw [lintegral_add_left (measurable_wassersteinOnePrimal_dirac_left ν),
        lintegral_wassersteinOnePrimal_dirac_left]
      simp
end MeasureTheory
