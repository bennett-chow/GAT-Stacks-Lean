/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.MeasureTheory.WassersteinP.Completeness

/-!
# The complete extended `p`-Wasserstein probability space

A separate type records the `p`-transport topology, preserving the weak
topology on Mathlib probability measures. For a real exponent `1 ≤ p` the
primal `p`-transport distance is an extended metric, and on a complete separable
metric space this extended metric space is complete. Infinite distances are
allowed. This is journal Proposition 2.3.
-/

open MeasureTheory ProbabilityMeasure Filter
open scoped ENNReal Topology

namespace MeasureTheory

/-- Probability measures with their primal `p`-transport topology. The ordinary
`ProbabilityMeasure` type retains its weak topology. -/
structure WassersteinP (p : ℝ) (X : Type*) [MeasurableSpace X] where
  /-- Equip a probability measure with the `p`-transport topology. -/
  ofProbabilityMeasure ::
  /-- Forget the `p`-transport topology. -/
  toProbabilityMeasure : ProbabilityMeasure X

namespace WassersteinP

variable {p : ℝ} {X : Type*} [MeasurableSpace X]

/-- Points of the `p`-transport space are determined by their underlying measure. -/
@[ext] theorem ext {μ ν : WassersteinP p X}
    (h : μ.toProbabilityMeasure = ν.toProbabilityMeasure) : μ = ν := by
  cases μ
  cases ν
  cases h
  rfl

variable [Fact (1 ≤ p)] [MetricSpace X] [BorelSpace X] [SecondCountableTopology X]
  [StandardBorelSpace X]

/-- **Journal Proposition 2.3, metric part.** For a real exponent `1 ≤ p`, the
primal `p`-transport distance is an extended metric. -/
noncomputable instance instEMetricSpace : EMetricSpace (WassersteinP p X) where
  edist μ ν := wassersteinPrimal p μ.toProbabilityMeasure ν.toProbabilityMeasure
  edist_self μ := wassersteinPrimal_self (zero_lt_one.trans_le Fact.out) μ.toProbabilityMeasure
  edist_comm μ ν := wassersteinPrimal_comm p μ.toProbabilityMeasure ν.toProbabilityMeasure
  edist_triangle μ ν ξ := wassersteinPrimal_triangle Fact.out
    μ.toProbabilityMeasure ν.toProbabilityMeasure ξ.toProbabilityMeasure
  eq_of_edist_eq_zero := fun {μ ν} h => ext
    ((wassersteinPrimal_eq_zero_iff Fact.out μ.toProbabilityMeasure ν.toProbabilityMeasure).mp h)

/-- The extended metric is exactly the primal `p`-transport distance. -/
theorem edist_eq (μ ν : WassersteinP p X) :
    edist μ ν = wassersteinPrimal p μ.toProbabilityMeasure ν.toProbabilityMeasure := rfl

/-- Convergence in `p`-transport implies weak convergence. -/
theorem continuous_toProbabilityMeasure :
    Continuous (toProbabilityMeasure : WassersteinP p X → ProbabilityMeasure X) := by
  apply continuous_iff_seqContinuous.mpr
  intro μs μ hμ
  apply tendsto_of_wassersteinOnePrimal_tendsto_zero
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_iff_edist_tendsto_0.mp hμ) (fun _ => bot_le)
    (fun n => wassersteinOnePrimal_le_wassersteinPrimal Fact.out _ _)

/-- **Journal Proposition 2.3, completeness.** For a real exponent `1 ≤ p`, the
extended `p`-transport space over a complete separable metric space is complete. -/
instance instCompleteSpace [CompleteSpace X] : CompleteSpace (WassersteinP p X) := by
  apply EMetric.complete_of_cauchySeq_tendsto
  intro μs hc
  obtain ⟨μ, _, hμ⟩ := exists_tendsto_wassersteinPrimal_of_cauchy Fact.out
    (fun n => (μs n).toProbabilityMeasure) (EMetric.cauchySeq_iff.mp hc)
  exact ⟨ofProbabilityMeasure μ, tendsto_iff_edist_tendsto_0.mpr hμ⟩

end WassersteinP

end MeasureTheory
