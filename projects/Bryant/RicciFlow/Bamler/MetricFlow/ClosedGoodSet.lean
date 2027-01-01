/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Compactness.MassDistributionGoodSet
import RicciFlow.Bamler.MetricFlow.DistanceDistortion
/-! # Closed good sets with small kernel transport distortion -/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
universe u v
namespace Bamler.MetricFlow
variable {I : Set ℝ}
/-- Positive masses of closed balls control pointwise distortion through its average. -/
theorem kernelTransportGap_le_of_closedBall_mass (F : MetricFlow I)
    (s t : I) (hst : s ≤ t) (μ : ProbabilityMeasure (F.Slice t))
    (hfin : metricMeanDistance (μ : Measure (F.Slice t)) μ ≠ ∞)
    {r a B : ℝ} (hr : 0 < r) (ha : 0 < a)
    (y₁ y₂ : F.Slice t)
    (h₁ : ENNReal.ofReal a ≤ (μ : Measure (F.Slice t)) (Metric.closedBall y₁ r))
    (h₂ : ENNReal.ofReal a ≤ (μ : Measure (F.Slice t)) (Metric.closedBall y₂ r))
    (hB : (∫ x, ∫ y, F.kernelTransportGap s t hst (x, y)
      ∂(μ : Measure (F.Slice t)) ∂(μ : Measure (F.Slice t))) ≤ B) :
    F.kernelTransportGap s t hst (y₁, y₂) ≤ B / a ^ 2 + 8 * r := by
  have hball (y : F.Slice t)
      (hy : ENNReal.ofReal a ≤ (μ : Measure (F.Slice t)) (Metric.closedBall y r)) :
      a ≤ (μ : Measure (F.Slice t)).real (Metric.ball y (2 * r)) := by
    apply (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp
    exact hy.trans (measure_mono (Metric.closedBall_subset_ball (by linarith)))
  have hm : a ^ 2 ≤ (μ : Measure (F.Slice t)).real (Metric.ball y₁ (2 * r)) *
      (μ : Measure (F.Slice t)).real (Metric.ball y₂ (2 * r)) := by
    rw [pow_two]
    exact mul_le_mul (hball y₁ h₁) (hball y₂ h₂) ha.le
      (ha.le.trans (hball y₁ h₁))
  have h := F.kernelTransportGap_le_of_ball_mass s t hst μ μ hfin y₁ y₂
    (sq_pos_of_pos ha) hm hB
  convert h using 1
  ring
end Bamler.MetricFlow

namespace Bamler.MetricFlow
variable {I : Set ℝ}
/-- The source mass, time and mean-distance hypotheses produce a closed good set at every
positive spatial scale. -/
theorem ConjugateHeatFlow.exists_closed_good_set_transportGap_scaled (F : MetricFlow I)
    {H : ℝ≥0} (hF : F.IsHConcentrated H) (μ : F.ConjugateHeatFlow)
    (s t : I) (hst : s ≤ t)
    (hfin : metricMeanDistance (μ.probability t : Measure (F.Slice t))
      (μ.probability t) ≠ ∞)
    {ζ a δ r : ℝ} (hζ : 0 < ζ) (hζ1 : ζ < 1) (ha : 0 < a) (hδ : 0 ≤ δ) (hr : 0 < r)
    (hb : ENNReal.ofReal a ≤ Bamler.Compactness.massDistribution (μ.probability t) r ζ)
    (htime : (t : ℝ) - s ≤ δ * r ^ 2)
    (hmean : (metricMeanDistance (μ.probability t : Measure (F.Slice t))
        (μ.probability t)).toReal -
      (metricMeanDistance (μ.probability s : Measure (F.Slice s))
        (μ.probability s)).toReal ≤ δ * r) :
    ∃ W : Set (F.Slice t), IsClosed W ∧ W.Nonempty ∧
      (μ.probability t : Measure (F.Slice t)) Wᶜ ≤ ENNReal.ofReal ζ ∧
      ∀ y₁ ∈ W, ∀ y₂ ∈ W, F.kernelTransportGap s t hst (y₁, y₂) ≤
        ((δ + Real.sqrt ((H : ℝ) * δ)) / a ^ 2 + 8 * ζ) * r := by
  obtain ⟨W, hWc, hWne, hWmass, hWball⟩ :=
    Bamler.Compactness.exists_closed_massDistribution_good_set (μ.probability t) r ζ hζ1 hb
  refine ⟨W, hWc, hWne, hWmass, ?_⟩
  have hroot : Real.sqrt ((H : ℝ) * ((t : ℝ) - s)) ≤
      Real.sqrt ((H : ℝ) * δ) * r := by
    calc
      _ ≤ Real.sqrt (((H : ℝ) * δ) * r ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith [mul_le_mul_of_nonneg_left htime H.coe_nonneg])
      _ = _ := by
        rw [Real.sqrt_mul (mul_nonneg H.coe_nonneg hδ), Real.sqrt_sq_eq_abs, abs_of_pos hr]
  have hB : (∫ x, ∫ y, F.kernelTransportGap s t hst (x, y)
      ∂(μ.probability t : Measure (F.Slice t))
      ∂(μ.probability t : Measure (F.Slice t))) ≤
      (δ + Real.sqrt ((H : ℝ) * δ)) * r := by
    have h := μ.integral_kernelTransportGap_sub_le F hF μ s t hst hfin
    nlinarith
  intro y₁ hy₁ y₂ hy₂
  have h := F.kernelTransportGap_le_of_closedBall_mass s t hst (μ.probability t)
    hfin (mul_pos hζ hr) ha y₁ y₂ (hWball y₁ hy₁) (hWball y₂ hy₂) hB
  convert h using 1
  ring
end Bamler.MetricFlow
