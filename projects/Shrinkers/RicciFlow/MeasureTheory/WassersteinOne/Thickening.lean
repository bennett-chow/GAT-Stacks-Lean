/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.Measure.CouplingThickening
import RicciFlow.MeasureTheory.WassersteinOne.OptimalCoupling

/-!
# Neighborhood mass bounds from primal transport distance
-/

open Set
open scoped ENNReal

namespace MeasureTheory.ProbabilityMeasure

/-- Transport controls the loss of mass when enlarging a measurable set. -/
theorem measure_compl_thickening_le_wassersteinOnePrimal
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [CompleteSpace X]
    (μ ν : ProbabilityMeasure X) {K : Set X} (hK : MeasurableSet K) {r : ℝ} (hr : 0 < r) :
    (μ : Measure X) (Metric.thickening r K)ᶜ ≤ (ν : Measure X) Kᶜ +
      wassersteinOnePrimal μ ν / ENNReal.ofReal r := by
  obtain ⟨q, hq, hcost⟩ := exists_isCoupling_lintegral_edist_eq μ ν
  simpa only [hcost] using hq.measure_compl_thickening_le hK hr

end MeasureTheory.ProbabilityMeasure
