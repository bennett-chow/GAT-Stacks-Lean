/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.WassersteinOne.Mixture
import RicciFlow.MeasureTheory.WassersteinOne.DiracMean
/-! # A variance bound for a mixed kernel error -/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
namespace MeasureTheory.ProbabilityMeasure
/-- A comparison against all Dirac masses bounds the error of composing a kernel
 by the square root of the mixing measure's independent-pair variance. -/
theorem wassersteinOnePrimal_comp_le_sqrt_variance_of_dirac_bound
    {X Y : Type*} [MetricSpace X] [CompleteSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y)
    (κ : Kernel Y X) [IsMarkovKernel κ]
    (hcross : ∀ y, wassersteinOnePrimal μ (κ y).toProbabilityMeasure ≤
      wassersteinOnePrimal ν (Measure.dirac y).toProbabilityMeasure) :
    wassersteinOnePrimal μ (κ ∘ₘ (ν : Measure Y)).toProbabilityMeasure ≤
      metricVariance (ν : Measure Y) ν ^ (1 / (2 : ℝ)) := by
  calc
    _ ≤ ∫⁻ y, wassersteinOnePrimal μ (κ y).toProbabilityMeasure ∂(ν : Measure Y) :=
      wassersteinOnePrimal_comp_le_lintegral μ ν κ
    _ ≤ ∫⁻ y, wassersteinOnePrimal ν (Measure.dirac y).toProbabilityMeasure
        ∂(ν : Measure Y) := lintegral_mono hcross
    _ = metricMeanDistance (ν : Measure Y) ν := by
      simp_rw [wassersteinOnePrimal_comm ν]
      exact lintegral_wassersteinOnePrimal_dirac_left (ν : Measure Y) ν
    _ ≤ _ := metricMeanDistance_le_sqrt_metricVariance _ _
end MeasureTheory.ProbabilityMeasure
