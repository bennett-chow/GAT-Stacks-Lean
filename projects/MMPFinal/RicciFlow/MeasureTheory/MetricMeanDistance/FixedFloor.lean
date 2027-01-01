/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.Measure.NormalizedFloor
import RicciFlow.MeasureTheory.MetricMeanDistance.FirstMoment
import RicciFlow.MeasureTheory.WassersteinOne.FirstMoment

/-!
# Fixed-floor endpoint costs and the transport background

The exact measure decomposition gives the independent cost identity,
including infinite costs. Row transport and an actual anchored first
moment bound the independent background cost, with its domains produced.
-/

noncomputable section
open MeasureTheory Filter
open scoped ENNReal

namespace MeasureTheory
/-- The actual independent endpoint cost has the same fixed-floor decomposition. -/
theorem metricMeanDistance_withDensity_add_div
    {Ω : Type*} [PseudoMetricSpace Ω] [MeasurableSpace Ω]
    {μ α : Measure Ω} {F : Ω → ℝ}
    (hF : ∀ᵐ x ∂μ, 0 ≤ F x) {ε c : ℝ} (hε : 0 ≤ ε) (hc : 0 < c)
    (hZ : 0 < ∫ x, F x ∂μ) :
    metricMeanDistance (μ.withDensity (fun x => ENNReal.ofReal ((F x + ε) / c))) α =
      ENNReal.ofReal ((∫ x, F x ∂μ) / c) *
        metricMeanDistance (μ.withDensity
          (fun x => ENNReal.ofReal (F x / (∫ y, F y ∂μ)))) α +
      ENNReal.ofReal (ε / c) * metricMeanDistance μ α := by
  rw [withDensity_add_div_eq_smul_normalized_add hF hε hc hZ]
  simp only [metricMeanDistance, lintegral_add_measure, lintegral_smul_measure, smul_eq_mul]
end MeasureTheory
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal
namespace MeasureTheory
/-- Row transport and one anchor control the actual independent background cost. -/
theorem metricMeanDistance_le_two_mul_first_moment_add_transport
    {Ω : Type*} [PseudoMetricSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    (α ν : ProbabilityMeasure Ω) (o : Ω) {S : ℝ} (hS : 0 ≤ S)
    (hα : Integrable (fun x => dist o x) (α : Measure Ω))
    (hW : ProbabilityMeasure.wassersteinOne α ν ≤ ENNReal.ofReal S) :
    metricMeanDistance (ν : Measure Ω) (α : Measure Ω) ≤
      ENNReal.ofReal (2 * (∫ x, dist o x ∂(α : Measure Ω)) + S) := by
  obtain ⟨hν, hmean⟩ := ProbabilityMeasure.integrable_dist_and_integral_le_of_wassersteinOne_le
    α ν o hS hα hW
  rw [metricMeanDistance_eq_ofReal_integral_integral_of_first_moments hα hν]
  apply ENNReal.ofReal_le_ofReal
  have hcost := (integrable_integral_dist_and_integral_le hα hν).2
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_mul] at hcost
  linarith
end MeasureTheory
