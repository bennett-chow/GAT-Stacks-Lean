/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Probability.Kernel.WeakContinuity
import RicciFlow.MeasureTheory.WassersteinOne.Space
import RicciFlow.Topology.EMetricSpace.DensePointwiseLimit
/-! # Actual Markov kernels from dense pointwise transport limits -/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
universe u v
namespace ProbabilityTheory.Kernel
/-- Nonexpansive probability rows that are transport-Cauchy on a dense set
produce an actual Markov kernel, with nonexpansive rows and pointwise primal
W1 convergence everywhere. Measurable dependence is proved from weak continuity. -/
theorem exists_limit_of_dense_wassersteinOne
    {X Y : Type*} [PseudoEMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopology Y] [CompleteSpace Y]
    {D : Set X} (hD : Dense D) (μ : ℕ → X → ProbabilityMeasure Y)
    (hμ : ∀ n, LipschitzWith 1 (fun x => WassersteinOne.ofProbabilityMeasure (μ n x)))
    (hc : ∀ x ∈ D, CauchySeq (fun n => WassersteinOne.ofProbabilityMeasure (μ n x))) :
    ∃ (κ : Kernel X Y) (_ : IsMarkovKernel κ),
      LipschitzWith 1 (fun x => WassersteinOne.ofProbabilityMeasure (κ x).toProbabilityMeasure) ∧
      ∀ x, Tendsto (fun n => wassersteinOnePrimal (μ n x) (κ x).toProbabilityMeasure)
        atTop (𝓝 0) := by
  obtain ⟨g, hg, hlim⟩ := LipschitzWith.exists_pointwise_limit_of_dense_one hD hμ hc
  let p : X → ProbabilityMeasure Y := fun x => (g x).toProbabilityMeasure
  have hp : Continuous p := WassersteinOne.continuous_toProbabilityMeasure.comp hg.continuous
  let κ := ofContinuousProbability p hp
  refine ⟨κ, inferInstance, ?_, fun x => ?_⟩
  · exact hg
  · exact tendsto_iff_edist_tendsto_0.mp (hlim x)
end ProbabilityTheory.Kernel
