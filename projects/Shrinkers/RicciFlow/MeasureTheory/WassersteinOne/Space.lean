/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.WassersteinOne.CauchyConvergence

/-!
# The complete extended Wasserstein probability space

A separate type records the transport topology, preserving the weak topology
on Mathlib probability measures. Infinite transport distances are allowed.
This supplies the p = 1 case of the paper's extended-metric completeness result.
-/

open MeasureTheory ProbabilityMeasure Filter
open scoped ENNReal Topology

namespace MeasureTheory
/-- Probability measures with their primal Wasserstein transport topology.
The ordinary `ProbabilityMeasure` type retains its weak topology. -/
structure WassersteinOne (X : Type*) [MeasurableSpace X] where
  /-- Equip a probability measure with the transport topology. -/
  ofProbabilityMeasure ::
  /-- Forget the transport topology. -/
  toProbabilityMeasure : ProbabilityMeasure X

namespace WassersteinOne
variable {X : Type*} [MeasurableSpace X]

/-- Transport-space points are determined by their underlying measure. -/
@[ext] theorem ext {μ ν : WassersteinOne X}
    (h : μ.toProbabilityMeasure = ν.toProbabilityMeasure) : μ = ν := by
  cases μ
  cases ν
  cases h
  rfl

variable [MetricSpace X] [BorelSpace X] [SecondCountableTopology X] [StandardBorelSpace X]

/-- The primal coupling cost defines an extended metric. -/
noncomputable instance instEMetricSpace : EMetricSpace (WassersteinOne X) where
  edist μ ν := wassersteinOnePrimal μ.toProbabilityMeasure ν.toProbabilityMeasure
  edist_self μ := wassersteinOnePrimal_self μ.toProbabilityMeasure
  edist_comm μ ν := wassersteinOnePrimal_comm μ.toProbabilityMeasure ν.toProbabilityMeasure
  edist_triangle μ ν ξ := wassersteinOnePrimal_triangle
    μ.toProbabilityMeasure ν.toProbabilityMeasure ξ.toProbabilityMeasure
  eq_of_edist_eq_zero := fun {μ ν} h =>
    ext ((wassersteinOnePrimal_eq_zero_iff μ.toProbabilityMeasure ν.toProbabilityMeasure).mp h)

/-- The extended metric is exactly the infimum of coupling costs. -/
theorem edist_eq (μ ν : WassersteinOne X) :
    edist μ ν = wassersteinOnePrimal μ.toProbabilityMeasure ν.toProbabilityMeasure := rfl
end WassersteinOne
end MeasureTheory

namespace MeasureTheory.WassersteinOne
variable {X : Type*} [MeasurableSpace X] [MetricSpace X] [BorelSpace X]
  [SecondCountableTopology X] [StandardBorelSpace X]

/-- Transport convergence implies weak convergence. -/
theorem continuous_toProbabilityMeasure :
    Continuous (toProbabilityMeasure : WassersteinOne X → ProbabilityMeasure X) := by
  apply continuous_iff_seqContinuous.mpr
  intro μs μ hμ
  exact tendsto_of_wassersteinOnePrimal_tendsto_zero
    (tendsto_iff_edist_tendsto_0.mp hμ)

/-- Primal Wasserstein probability space is complete when its underlying
metric space is complete and separable. -/
instance instCompleteSpace [CompleteSpace X] : CompleteSpace (WassersteinOne X) := by
  apply EMetric.complete_of_cauchySeq_tendsto
  intro μs hc
  obtain ⟨μ, _, hμ⟩ := exists_tendsto_wassersteinOnePrimal_of_cauchy
    (fun n => (μs n).toProbabilityMeasure) (EMetric.cauchySeq_iff.mp hc)
  exact ⟨ofProbabilityMeasure μ, tendsto_iff_edist_tendsto_0.mpr hμ⟩
end MeasureTheory.WassersteinOne
