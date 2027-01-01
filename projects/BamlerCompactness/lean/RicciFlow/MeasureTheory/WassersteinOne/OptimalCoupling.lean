/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.Measure.CouplingOptimal
import RicciFlow.MeasureTheory.WassersteinOne.Primal

/-!
# Attainment of the primal Wasserstein infimum

An optimal coupling exists on complete separable metric spaces. The result
retains extended costs and does not assume finite first moments.
-/

namespace MeasureTheory.ProbabilityMeasure

/-- The primal transport infimum is the cost of an actual coupling. -/
theorem exists_isCoupling_lintegral_edist_eq
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [CompleteSpace X]
    (μ ν : ProbabilityMeasure X) :
    ∃ q : Measure (X × X), q.IsCoupling (μ : Measure X) (ν : Measure X) ∧
      (∫⁻ p, edist p.1 p.2 ∂q) = wassersteinOnePrimal μ ν := by
  obtain ⟨q, hq, hmin⟩ := exists_isCoupling_min_lintegral μ ν
    (c := fun p => dist p.1 p.2) (by fun_prop) (fun _ => dist_nonneg)
  simp only [← edist_dist] at hmin
  refine ⟨q, hq, le_antisymm ?_ (wassersteinOnePrimal_le_cost μ ν hq)⟩
  exact le_iInf fun q' => le_iInf fun hq' => hmin q' hq'

end MeasureTheory.ProbabilityMeasure
