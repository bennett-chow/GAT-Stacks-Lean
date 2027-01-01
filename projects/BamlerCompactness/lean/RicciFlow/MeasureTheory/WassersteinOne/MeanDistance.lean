/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.MetricMeanDistance.Basic
import RicciFlow.MeasureTheory.WassersteinOne.PrimalMetric
/-! # Transport and independent mean distance
Coupling marginals and the pointwise triangle inequality control self-means
and cross-means without extra moment or completeness hypotheses.
-/
open MeasureTheory MeasureTheory.ProbabilityMeasure Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
universe u v
namespace MeasureTheory

/-- Any coupling bounds the difference of independent self-means by twice its cost. -/
theorem metricMeanDistance_self_le_add_two_mul_coupling_cost {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    (μ ν : ProbabilityMeasure X) {q : Measure (X × X)}
    (hq : q.IsCoupling (μ : Measure X) (ν : Measure X)) :
    metricMeanDistance (μ : Measure X) μ ≤ metricMeanDistance (ν : Measure X) ν +
      2 * ∫⁻ p, edist p.1 p.2 ∂q := by
  let := hq.isProbabilityMeasure
  have hμ : metricMeanDistance (μ : Measure X) μ =
      ∫⁻ p, ∫⁻ p', edist p.1 p'.1 ∂q ∂q := by
    rw [← hq.fst_eq]
    exact metricMeanDistance_map q q Prod.fst measurable_fst
  have hν : metricMeanDistance (ν : Measure X) ν =
      ∫⁻ p, ∫⁻ p', edist p.2 p'.2 ∂q ∂q := by
    rw [← hq.snd_eq]
    exact metricMeanDistance_map q q Prod.snd measurable_snd
  rw [hμ, hν]
  calc
    _ ≤ ∫⁻ p, ∫⁻ p', edist p.1 p.2 + edist p.2 p'.2 + edist p'.1 p'.2 ∂q ∂q := by
      apply lintegral_mono
      intro p
      apply lintegral_mono
      intro p'
      simpa only [edist_comm p'.2 p'.1] using edist_triangle4 p.1 p.2 p'.2 p'.1
    _ = _ := by
      have hinner (p : X × X) :
          (∫⁻ p', edist p.1 p.2 + edist p.2 p'.2 + edist p'.1 p'.2 ∂q) =
            edist p.1 p.2 + (∫⁻ p', edist p.2 p'.2 ∂q) + ∫⁻ p', edist p'.1 p'.2 ∂q := by
        rw [lintegral_add_left (f := fun p' : X × X => edist p.1 p.2 + edist p.2 p'.2)
          (by fun_prop),
          lintegral_add_left measurable_const]
        simp
      simp_rw [hinner]
      rw [lintegral_add_left (f := fun p : X × X =>
          edist p.1 p.2 + ∫⁻ p', edist p.2 p'.2 ∂q) (by fun_prop),
        lintegral_add_left measurable_edist]
      simp [two_mul, add_assoc, add_comm]
/-- Independent self-means differ by at most twice the primal transport cost. -/
theorem metricMeanDistance_self_le_add_two_mul_wassersteinOnePrimal {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    (μ ν : ProbabilityMeasure X) :
    metricMeanDistance (μ : Measure X) μ ≤ metricMeanDistance (ν : Measure X) ν +
      2 * wassersteinOnePrimal μ ν := by
  simp only [wassersteinOnePrimal, ENNReal.mul_iInf_of_ne (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (by norm_num : (2 : ℝ≥0∞) ≠ ∞), ENNReal.add_iInf]
  exact le_iInf (fun q => le_iInf (fun hq =>
    metricMeanDistance_self_le_add_two_mul_coupling_cost μ ν hq))
/-- The independent coupling bounds primal transport by the independent mean distance. -/
theorem wassersteinOnePrimal_le_metricMeanDistance {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    (μ ν : ProbabilityMeasure X) :
    wassersteinOnePrimal μ ν ≤ metricMeanDistance (μ : Measure X) ν := by
  rw [metricMeanDistance_eq_lintegral_prod]
  exact wassersteinOnePrimal_le_cost μ ν (Measure.isCoupling_prod _ _)
/-- Independent cross-mean distance is at most transport plus one self-mean. -/
theorem metricMeanDistance_le_self_add_wassersteinOnePrimal {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    (μ ν : ProbabilityMeasure X) :
    metricMeanDistance (μ : Measure X) ν ≤ metricMeanDistance (ν : Measure X) ν +
      wassersteinOnePrimal μ ν := by
  simp only [wassersteinOnePrimal, ENNReal.add_iInf]
  apply le_iInf
  intro q
  apply le_iInf
  intro hq
  have hμ : metricMeanDistance (μ : Measure X) ν =
      ∫⁻ p, ∫⁻ z, edist p.1 z ∂(ν : Measure X) ∂q := by
    rw [← hq.fst_eq]
    unfold metricMeanDistance Measure.fst
    exact lintegral_map (by fun_prop) measurable_fst
  have hν : metricMeanDistance (ν : Measure X) ν =
      ∫⁻ p, ∫⁻ z, edist p.2 z ∂(ν : Measure X) ∂q := by
    conv_lhs => arg 1; rw [← hq.snd_eq]
    unfold metricMeanDistance Measure.snd
    exact lintegral_map (by fun_prop) measurable_snd
  rw [hμ, hν]
  calc
    _ ≤ ∫⁻ p, ∫⁻ z, edist p.1 p.2 + edist p.2 z ∂(ν : Measure X) ∂q :=
      lintegral_mono (fun p => lintegral_mono (fun z => edist_triangle p.1 p.2 z))
    _ = _ := by
      simp_rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
      rw [lintegral_add_left measurable_edist]
      exact add_comm _ _
/-- One self-variance controls the excess of independent mean distance over transport. -/
theorem metricMeanDistance_le_wassersteinOnePrimal_add_sqrt_variance
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] (μ ν : ProbabilityMeasure X) :
    metricMeanDistance (μ : Measure X) ν ≤ wassersteinOnePrimal μ ν +
      metricVariance (ν : Measure X) ν ^ (1 / (2 : ℝ)) := by
  calc
    _ ≤ metricMeanDistance (ν : Measure X) ν + wassersteinOnePrimal μ ν :=
      metricMeanDistance_le_self_add_wassersteinOnePrimal μ ν
    _ ≤ _ := by
      rw [add_comm (wassersteinOnePrimal μ ν)]
      exact add_le_add (metricMeanDistance_le_sqrt_metricVariance (ν : Measure X) ν) le_rfl

end MeasureTheory
