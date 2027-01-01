/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.MetricVariance.WeakConvergence
/-! # Passing varying variance bounds to weak limits -/
open Filter
open scoped ENNReal Topology
namespace MeasureTheory
/-- An eventual variance bound converging in extended nonnegative reals passes
to the pair of weak limits. Finite moments and finite limiting bounds are not required. -/
theorem metricVariance_le_of_tendsto_bound
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X]
    {μs νs : ℕ → ProbabilityMeasure X} {μ ν : ProbabilityMeasure X}
    {c : ℕ → ℝ≥0∞} {C : ℝ≥0∞}
    (hμ : Tendsto μs atTop (𝓝 μ)) (hν : Tendsto νs atTop (𝓝 ν))
    (hc : Tendsto c atTop (𝓝 C))
    (hbound : ∀ᶠ n in atTop, metricVariance (μs n : Measure X) (νs n) ≤ c n) :
    metricVariance (μ : Measure X) ν ≤ C :=
  (metricVariance_le_liminf_of_tendsto hμ hν).trans
    ((Filter.liminf_le_liminf hbound).trans_eq hc.liminf_eq)
end MeasureTheory
