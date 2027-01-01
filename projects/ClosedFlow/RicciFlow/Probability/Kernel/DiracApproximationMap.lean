/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Probability.Kernel.DiracApproximation
import RicciFlow.MeasureTheory.WassersteinOne.Isometry
import Mathlib.Probability.Kernel.Composition.MapComap
/-! # Uniqueness of Dirac-model kernels under isometric target maps -/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
universe u v w
namespace ProbabilityTheory.Kernel
/-- The same approximating Dirac models determine compatible kernels after an
isometric target map. Neither source-point measurability of the indexed model
nor completeness or nonemptiness of the kernel source is required. -/
theorem map_eq_of_dirac_approximation_bounds
    {A X Y Y' Z : Type*} [MeasurableSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopology Y] [CompleteSpace Y]
    [MetricSpace Y'] [MeasurableSpace Y'] [BorelSpace Y']
    [SecondCountableTopology Y'] [StandardBorelSpace Y']
    [PseudoMetricSpace Z] [MeasurableSpace Z]
    (j : Y → Y') (hj : Isometry j)
    (i : X → Z) (μ : A → ProbabilityMeasure Z) (ν : A → ProbabilityMeasure Y)
    (happrox : ∀ x, ∃ p : ℕ → A,
      Tendsto (fun n => wassersteinOnePrimal (μ (p n))
        (Measure.dirac (i x)).toProbabilityMeasure) atTop (𝓝 0))
    (κ : Kernel X Y) (κ' : Kernel X Y') [IsMarkovKernel κ] [IsMarkovKernel κ']
    (hκ : ∀ a x, wassersteinOnePrimal (ν a) (κ x).toProbabilityMeasure ≤
      wassersteinOnePrimal (μ a) (Measure.dirac (i x)).toProbabilityMeasure)
    (hκ' : ∀ a x, wassersteinOnePrimal ((ν a).map j) (κ' x).toProbabilityMeasure ≤
      wassersteinOnePrimal (μ a) (Measure.dirac (i x)).toProbabilityMeasure) :
    κ.map j = κ' := by
  have : IsMarkovKernel (κ.map j) := IsMarkovKernel.map κ hj.continuous.measurable
  apply eq_of_dirac_approximation_bounds i μ (fun a => (ν a).map j) happrox
  · intro a x
    have he : ((κ.map j) x).toProbabilityMeasure = (κ x).toProbabilityMeasure.map j := by
      apply ProbabilityMeasure.toMeasure_injective
      simp only [Measure.coe_toProbabilityMeasure, ProbabilityMeasure.toMeasure_map,
        Kernel.map_apply _ hj.continuous.measurable]
    rw [he, wassersteinOnePrimal_map_eq _ _ hj]
    exact hκ a x
  · exact hκ'
end ProbabilityTheory.Kernel
