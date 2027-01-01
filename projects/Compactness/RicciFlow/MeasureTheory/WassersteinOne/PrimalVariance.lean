/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.WassersteinOne.Primal
import RicciFlow.MeasureTheory.WassersteinOne.Variance

/-!
# Metric variance and primal Wasserstein distance

These are the two transport comparisons in Lemma 2.8 of Bamler's compactness
paper, for its coupling-infimum definition of Wasserstein distance. Together
with the square-root variance triangle theorem they cover every assertion
of that lemma. No moment finiteness or strong-duality premise occurs.
-/

open MeasureTheory
open scoped ENNReal

namespace MeasureTheory.ProbabilityMeasure
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X]
/-- Bamler's lower Wasserstein comparison for the actual infimum over coupling
costs. The independent product supplies an admissible coupling. -/
theorem wassersteinOnePrimal_le_metricVariance_rpow_half (μ ν : ProbabilityMeasure X) :
    wassersteinOnePrimal μ ν ≤
      metricVariance (μ : Measure X) (ν : Measure X) ^ (1 / (2 : ℝ)) := by
  have hm := lintegral_le_lintegral_sq_rpow_half
    ((μ : Measure X).prod (ν : Measure X)) (f := fun p : X × X => edist p.1 p.2)
    (by fun_prop)
  have hv : (∫⁻ p : X × X, edist p.1 p.2 ^ 2 ∂(μ : Measure X).prod (ν : Measure X)) =
      metricVariance (μ : Measure X) (ν : Measure X) :=
    lintegral_prod _ (by fun_prop)
  rw [hv] at hm
  exact (wassersteinOnePrimal_le_cost μ ν
    (Measure.isCoupling_prod (μ : Measure X) (ν : Measure X))).trans hm
/-- Bamler's upper Wasserstein comparison for the primal transport distance.
The direct dual estimate and weak duality suffice; strong duality is not assumed. -/
theorem metricVariance_rpow_half_le_wassersteinOnePrimal_add (μ ν : ProbabilityMeasure X) :
    metricVariance (μ : Measure X) (ν : Measure X) ^ (1 / (2 : ℝ)) ≤
      wassersteinOnePrimal μ ν +
        metricVariance (μ : Measure X) (μ : Measure X) ^ (1 / (2 : ℝ)) +
        metricVariance (ν : Measure X) (ν : Measure X) ^ (1 / (2 : ℝ)) :=
  (metricVariance_rpow_half_le_wassersteinOne_add μ ν).trans
    (add_le_add (add_le_add (wassersteinOne_le_wassersteinOnePrimal μ ν) le_rfl) le_rfl)
end MeasureTheory.ProbabilityMeasure
