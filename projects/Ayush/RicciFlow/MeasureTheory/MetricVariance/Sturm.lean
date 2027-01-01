/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.MeasureTheory.MetricVariance.Triangle
/-! # Sturm's variance and bilinearity of the variance
Journal Remark 2.7. Sturm's variance of a measure is the infimum over points of the variance
from a point mass. For probability measures it is comparable with the variance:
`VarSturm(μ) ≤ Var(μ) ≤ 4 VarSturm(μ)`, the second inequality by the square-root triangle
inequality (journal Lemma 2.8). The variance is bilinear under finite combinations of measures
with nonnegative weights.
-/
open MeasureTheory
open scoped ENNReal
namespace MeasureTheory
variable {X : Type*} [MetricSpace X] [MeasurableSpace X]

/-- Sturm's variance: the infimum over points of the variance from the point mass. -/
noncomputable def sturmVariance (μ : Measure X) : ℝ≥0∞ :=
  ⨅ x, metricVariance (Measure.dirac x) μ

variable [BorelSpace X]

/-- Sturm's variance of a probability measure is at most its variance. -/
theorem sturmVariance_le_metricVariance (μ : Measure X) [IsProbabilityMeasure μ] :
    sturmVariance μ ≤ metricVariance μ μ := by
  calc sturmVariance μ = ∫⁻ _, sturmVariance μ ∂μ := by
        rw [lintegral_const, measure_univ, mul_one]
    _ ≤ ∫⁻ x, metricVariance (Measure.dirac x) μ ∂μ := lintegral_mono fun x => iInf_le _ x
    _ = metricVariance μ μ := by simp only [metricVariance_dirac_left]; rfl

/-- The variance of a probability measure is at most four times Sturm's variance. -/
theorem metricVariance_le_four_mul_sturmVariance [SecondCountableTopology X] (μ : Measure X)
    [IsProbabilityMeasure μ] : metricVariance μ μ ≤ 4 * sturmVariance μ := by
  rw [sturmVariance, ENNReal.mul_iInf_of_ne (by norm_num) (by norm_num)]
  refine le_iInf fun x => ?_
  have h := metricVariance_rpow_half_triangle μ (Measure.dirac x) μ
  rw [metricVariance_comm μ (Measure.dirac x), ← two_mul] at h
  have h2 := ENNReal.rpow_le_rpow h (by norm_num : (0 : ℝ) ≤ 2)
  have e (a : ℝ≥0∞) : (a ^ (1 / (2 : ℝ))) ^ (2 : ℝ) = a := by
    rw [← ENNReal.rpow_mul]; norm_num
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2), e, e, ENNReal.rpow_two] at h2
  exact h2.trans_eq (by norm_num)

/-- The variance is bilinear under finite combinations of measures with nonnegative weights. -/
theorem metricVariance_finset_sum [SecondCountableTopology X] {ι κ : Type*}
    (s : Finset ι) (t : Finset κ) (a : ι → ℝ≥0∞) (b : κ → ℝ≥0∞) (μ : ι → Measure X)
    (ν : κ → Measure X) [∀ j, SFinite (ν j)] :
    metricVariance (∑ i ∈ s, a i • μ i) (∑ j ∈ t, b j • ν j) =
      ∑ i ∈ s, ∑ j ∈ t, a i * b j * metricVariance (μ i) (ν j) := by
  have hinner (x : X) : ∫⁻ y, edist x y ^ 2 ∂(∑ j ∈ t, b j • ν j) =
      ∑ j ∈ t, b j * ∫⁻ y, edist x y ^ 2 ∂ν j := by
    rw [lintegral_finsetSum_measure]
    simp only [lintegral_smul_measure, smul_eq_mul]
  have hmeas (j : κ) : Measurable fun x => ∫⁻ y, edist x y ^ 2 ∂ν j :=
    (measurable_edist.pow_const 2).lintegral_prod_right'
  simp only [metricVariance, hinner, lintegral_finsetSum_measure, lintegral_smul_measure,
    smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lintegral_finsetSum _ fun j _ => ((hmeas j).const_mul _), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [lintegral_const_mul _ (hmeas j)]
  ring
end MeasureTheory
