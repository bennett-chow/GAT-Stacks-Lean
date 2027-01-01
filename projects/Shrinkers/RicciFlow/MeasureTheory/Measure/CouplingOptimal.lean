/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.Measure.CouplingCompactness
import RicciFlow.MeasureTheory.Measure.IntegralCost

/-!
# Optimal couplings for continuous nonnegative costs

Compactness of the coupling set and lower semicontinuity of its cost produce
an actual minimizing joint measure, including the infinite-cost case.
-/

namespace MeasureTheory.ProbabilityMeasure

/-- A continuous nonnegative cost attains its minimum among the couplings of
probabilities on complete separable metric spaces. -/
theorem exists_isCoupling_min_lintegral
    {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopology X] [SecondCountableTopology Y]
    [CompleteSpace X] [CompleteSpace Y]
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y) {c : X × Y → ℝ}
    (hc : Continuous c) (hc0 : ∀ p, 0 ≤ c p) :
    ∃ q : Measure (X × Y), q.IsCoupling (μ : Measure X) (ν : Measure Y) ∧
      ∀ q' : Measure (X × Y), q'.IsCoupling (μ : Measure X) (ν : Measure Y) →
        (∫⁻ p, ENNReal.ofReal (c p) ∂q) ≤ ∫⁻ p, ENNReal.ofReal (c p) ∂q' := by
  let S := {q : ProbabilityMeasure (X × Y) |
      (q : Measure (X × Y)).IsCoupling (μ : Measure X) (ν : Measure Y)}
  have hS : S.Nonempty := ⟨((μ : Measure X).prod (ν : Measure Y)).toProbabilityMeasure,
    Measure.isCoupling_prod _ _⟩
  obtain ⟨q, hq, hmin⟩ := LowerSemicontinuousOn.exists_isMinOn hS
    (isCompact_setOf_isCoupling μ ν)
    ((lowerSemicontinuous_lintegral_ofReal hc hc0).lowerSemicontinuousOn S)
  refine ⟨q, hq, ?_⟩
  intro q' hq'
  let : IsProbabilityMeasure q' := hq'.isProbabilityMeasure
  exact hmin (a := q'.toProbabilityMeasure) hq'

end MeasureTheory.ProbabilityMeasure
