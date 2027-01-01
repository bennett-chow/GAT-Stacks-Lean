/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.TransportGapLipschitz
import RicciFlow.MeasureTheory.Integral.LocalBound
import Mathlib.Tactic.Ring
/-! # Distance distortion between nearby time slices: journal Lemma 4.4
The proof integrates the Lipschitz comparison over two positive-mass balls.
The journal's square-root coefficient is one; the pinned arXiv version has three.
-/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
universe u
namespace Bamler.MetricFlow
variable {I : Set ℝ}

/-- A nonnegative integral bound and two positive-mass balls control the transport gap. -/
theorem kernelTransportGap_le_of_ball_mass (F : MetricFlow.{u} I)
    (s t : I) (hst : s ≤ t) (μ ν : ProbabilityMeasure (F.Slice t))
    (hfin : metricMeanDistance (μ : Measure (F.Slice t)) ν ≠ ∞)
    (y₁ y₂ : F.Slice t) {r γ B : ℝ} (hγ : 0 < γ)
    (hmass : γ ≤ (μ : Measure (F.Slice t)).real (Metric.ball y₁ r) *
      (ν : Measure (F.Slice t)).real (Metric.ball y₂ r))
    (hB : (∫ x, ∫ y, F.kernelTransportGap s t hst (x, y)
      ∂(ν : Measure (F.Slice t)) ∂(μ : Measure (F.Slice t))) ≤ B) :
    F.kernelTransportGap s t hst (y₁, y₂) ≤ B / γ + 4 * r := by
  let R := (μ : Measure (F.Slice t)).prod (ν : Measure (F.Slice t))
  let S := Metric.ball y₁ r ×ˢ Metric.ball y₂ r
  have hS : MeasurableSet S := Metric.isOpen_ball.measurableSet.prod
    Metric.isOpen_ball.measurableSet
  have hmass' : γ ≤ R.real S := by
    simpa only [R, S, Measure.real, Measure.prod_prod, ENNReal.toReal_mul] using hmass
  have hpos : 0 < R.real S := hγ.trans_le hmass'
  have hgi := F.integrable_kernelTransportGap s t hst μ ν hfin
  have hbound := le_integral_div_measure_add_of_local_le R hgi
    (F.kernelTransportGap_nonneg s t hst) hS hpos
    (c := F.kernelTransportGap s t hst (y₁, y₂)) (e := 4 * r) (fun p hp => ?_)
  · have hBi : (∫ p, F.kernelTransportGap s t hst p ∂R) ≤ B := by
      rw [integral_prod _ hgi]
      exact hB
    have hBn : 0 ≤ B := (F.integral_kernelTransportGap_nonneg s t hst μ ν).trans hB
    calc
      _ ≤ (∫ p, F.kernelTransportGap s t hst p ∂R) / R.real S + 4 * r := hbound
      _ ≤ B / R.real S + 4 * r :=
        add_le_add (div_le_div_of_nonneg_right hBi hpos.le) le_rfl
      _ ≤ B / γ + 4 * r :=
        add_le_add (div_le_div_of_nonneg_left hBn hγ hmass') le_rfl
  · have hp₁ : dist y₁ p.1 < r := by
      simpa only [Metric.mem_ball, dist_comm] using hp.1
    have hp₂ : dist y₂ p.2 < r := by
      simpa only [Metric.mem_ball, dist_comm] using hp.2
    have h := F.kernelTransportGap_le_add s t hst y₁ y₂ p.1 p.2
    linarith


theorem ConjugateHeatFlow.kernelTransportGap_le_of_mean_distance
    (F : MetricFlow.{u} I) {H : ℝ≥0} (hF : F.IsHConcentrated H)
    (μ ν : F.ConjugateHeatFlow) (s t : I) (hst : s ≤ t)
    (hfin : metricMeanDistance (μ.probability t : Measure (F.Slice t))
      (ν.probability t) ≠ ∞)
    (y₁ y₂ : F.Slice t) {α β γ r : ℝ} (hα : 0 ≤ α) (hr : 0 < r) (hγ : 0 < γ)
    (htime : (t : ℝ) - s ≤ α * r ^ 2)
    (hmean : (metricMeanDistance (μ.probability t : Measure (F.Slice t))
        (ν.probability t)).toReal -
      (metricMeanDistance (μ.probability s : Measure (F.Slice s))
        (ν.probability s)).toReal ≤ β * r)
    (hmass : γ ≤ (μ.probability t : Measure (F.Slice t)).real (Metric.ball y₁ r) *
      (ν.probability t : Measure (F.Slice t)).real (Metric.ball y₂ r)) :
    F.kernelTransportGap s t hst (y₁, y₂) ≤
      ((β + Real.sqrt ((H : ℝ) * α)) / γ + 4) * r := by
  have hroot : Real.sqrt ((H : ℝ) * ((t : ℝ) - s)) ≤
      Real.sqrt ((H : ℝ) * α) * r := by
    calc
      _ ≤ Real.sqrt (((H : ℝ) * α) * r ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith [mul_le_mul_of_nonneg_left htime H.coe_nonneg])
      _ = _ := by
        rw [Real.sqrt_mul (mul_nonneg H.coe_nonneg hα), Real.sqrt_sq_eq_abs, abs_of_pos hr]
  have hbound := μ.integral_kernelTransportGap_sub_le F hF ν s t hst hfin
  have hB : (∫ x, ∫ y, F.kernelTransportGap s t hst (x, y)
      ∂(ν.probability t : Measure (F.Slice t)) ∂(μ.probability t : Measure (F.Slice t))) ≤
      (β + Real.sqrt ((H : ℝ) * α)) * r := by nlinarith
  have h := F.kernelTransportGap_le_of_ball_mass s t hst
    (μ.probability t) (ν.probability t) hfin y₁ y₂ hγ hmass hB
  convert h using 1
  ring

theorem ConjugateHeatFlow.distance_distortion_bound
    (F : MetricFlow.{u} I) {H : ℝ≥0} (hF : F.IsHConcentrated H)
    (μ : F.ConjugateHeatFlow) (s t : I) (hst : s ≤ t)
    (hfin : metricMeanDistance (μ.probability t : Measure (F.Slice t))
      (μ.probability t) ≠ ∞)
    (y₁ y₂ : F.Slice t) {α β γ r : ℝ} (hα : 0 < α) (hr : 0 < r) (hγ : 0 < γ)
    (htime : (t : ℝ) - s ≤ α * r ^ 2)
    (hmean : (∫ x, ∫ y, dist x y
        ∂(μ.probability t : Measure (F.Slice t)) ∂(μ.probability t : Measure (F.Slice t))) -
      (∫ x, ∫ y, dist x y
        ∂(μ.probability s : Measure (F.Slice s)) ∂(μ.probability s : Measure (F.Slice s)))
        ≤ β * r)
    (hmass : γ ≤ (μ.probability t : Measure (F.Slice t)).real (Metric.ball y₁ r) *
      (μ.probability t : Measure (F.Slice t)).real (Metric.ball y₂ r)) :
    0 ≤ dist y₁ y₂ - (wassersteinOnePrimal (F.kernelProbability s t hst y₁)
      (F.kernelProbability s t hst y₂)).toReal ∧
    dist y₁ y₂ - (wassersteinOnePrimal (F.kernelProbability s t hst y₁)
      (F.kernelProbability s t hst y₂)).toReal ≤
      ((β + Real.sqrt ((H : ℝ) * α)) / γ + 4) * r := by
  refine ⟨F.kernelTransportGap_nonneg s t hst (y₁, y₂), ?_⟩
  have hms : metricMeanDistance (μ.probability s : Measure (F.Slice s))
      (μ.probability s) ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hfin, by finiteness⟩)
      (μ.metricMeanDistance_le_add F hF μ s t hst)
  apply μ.kernelTransportGap_le_of_mean_distance F hF μ s t hst hfin y₁ y₂
    hα.le hr hγ htime ?_ hmass
  simpa only [metricMeanDistance_toReal_eq_integral_integral _ _ hfin,
    metricMeanDistance_toReal_eq_integral_integral _ _ hms] using hmean
end Bamler.MetricFlow
