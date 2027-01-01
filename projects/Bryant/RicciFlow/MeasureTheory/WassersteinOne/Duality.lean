/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.WassersteinOne.BoundedCostDuality
import RicciFlow.MeasureTheory.WassersteinOne.Truncation

/-! # Extended Kantorovich–Rubinstein equality

The actual coupling infimum equals the bounded Lipschitz test supremum.
The argument uses finite transport duality, bounded-cost approximation,
and compactness to remove both the approximation error and the distance truncation.
No finite-moment hypothesis is imposed.
-/

namespace MeasureTheory.ProbabilityMeasure
open scoped ENNReal NNReal

/-- Strong Kantorovich–Rubinstein duality: the coupling infimum is bounded by the supremum
of bounded 1-Lipschitz tests, including infinite first moments. -/
theorem wassersteinOnePrimal_le_wassersteinOne
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [CompleteSpace X] (μ ν : ProbabilityMeasure X) :
    ProbabilityMeasure.wassersteinOnePrimal μ ν ≤ ProbabilityMeasure.wassersteinOne μ ν := by
  by_cases htop : ProbabilityMeasure.wassersteinOne μ ν = ∞
  · rw [htop]
    exact le_top
  apply ProbabilityMeasure.wassersteinOnePrimal_le_of_truncated_couplings μ ν
  intro n
  obtain ⟨Q,hQ,hcost⟩ := exists_isCoupling_truncated_cost_le_of_tests μ ν (n : ℝ≥0)
    (ProbabilityMeasure.wassersteinOne μ ν).toReal ENNReal.toReal_nonneg (by
      intro f hf _
      exact (ENNReal.ofReal_le_iff_le_toReal htop).mp
        (ProbabilityMeasure.ofReal_integral_sub_le_wassersteinOne μ ν f hf))
  refine ⟨Q,hQ,?_⟩
  simpa only [ENNReal.coe_natCast, ENNReal.ofReal_toReal htop] using hcost

/-- The full extended Kantorovich–Rubinstein equality on complete separable metric spaces. -/
theorem wassersteinOnePrimal_eq_wassersteinOne
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [CompleteSpace X] (μ ν : ProbabilityMeasure X) :
    ProbabilityMeasure.wassersteinOnePrimal μ ν = ProbabilityMeasure.wassersteinOne μ ν :=
  le_antisymm (wassersteinOnePrimal_le_wassersteinOne μ ν)
    (ProbabilityMeasure.wassersteinOne_le_wassersteinOnePrimal μ ν)

end MeasureTheory.ProbabilityMeasure
