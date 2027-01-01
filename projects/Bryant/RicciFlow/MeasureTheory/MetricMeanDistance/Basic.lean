/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.MetricVariance
import RicciFlow.MeasureTheory.Integral.SecondMoment
import Mathlib.MeasureTheory.Integral.Prod
/-! # Independent mean distance
Nonnegative extended integrals retain infinite first moments. Real integral
formulas record the finiteness needed for Fubini.
-/
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
universe u v
namespace MeasureTheory

/-- The expected distance of two independent samples, allowing infinite first moments. -/
noncomputable def metricMeanDistance {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ ν : Measure X) : ℝ≥0∞ := ∫⁻ x, ∫⁻ y, edist x y ∂ν ∂μ
/-- Independent mean distance is the integral of distance on the product. -/
theorem metricMeanDistance_eq_lintegral_prod {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    (μ ν : Measure X) [SFinite ν] :
    metricMeanDistance μ ν = ∫⁻ p : X × X, edist p.1 p.2 ∂μ.prod ν := by
  exact (lintegral_prod _ measurable_edist.aemeasurable).symm
/-- Independent mean distance is symmetric, including infinite moments. -/
theorem metricMeanDistance_comm {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    (μ ν : Measure X) [SFinite μ] [SFinite ν] :
    metricMeanDistance μ ν = metricMeanDistance ν μ := by
  unfold metricMeanDistance
  rw [lintegral_lintegral_swap measurable_edist.aemeasurable]
  simp only [edist_comm]
/-- A common measurable pushforward pulls the independent mean back to the source. -/
theorem metricMeanDistance_map {A X : Type*} [MeasurableSpace A]
    [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    (μ ν : Measure A) [SFinite ν] (f : A → X) (hf : Measurable f) :
    metricMeanDistance (μ.map f) (ν.map f) =
      ∫⁻ x, ∫⁻ y, edist (f x) (f y) ∂ν ∂μ := by
  unfold metricMeanDistance
  rw [lintegral_map (by fun_prop) hf]
  apply lintegral_congr
  intro x
  exact lintegral_map (by fun_prop) hf
/-- Isometric pushforward preserves independent mean distance. -/
theorem metricMeanDistance_map_isometry {X : Type u} {Y : Type v}
    [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [PseudoMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    (μ ν : Measure X) [SFinite ν] {f : X → Y} (hf : Isometry f) :
    metricMeanDistance (μ.map f) (ν.map f) = metricMeanDistance μ ν := by
  rw [metricMeanDistance_map μ ν f hf.continuous.measurable]
  simp only [hf.edist_eq, metricMeanDistance]
/-- The independent first moment is bounded by the square root of the second moment. -/
theorem metricMeanDistance_le_sqrt_metricVariance {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    metricMeanDistance μ ν ≤ metricVariance μ ν ^ (1 / (2 : ℝ)) := by
  rw [metricMeanDistance_eq_lintegral_prod]
  have hv : metricVariance μ ν = ∫⁻ p : X × X, edist p.1 p.2 ^ 2 ∂μ.prod ν :=
    (lintegral_prod _ (measurable_edist.pow_const 2).aemeasurable).symm
  rw [hv]
  exact lintegral_le_lintegral_sq_rpow_half (μ.prod ν) measurable_edist.aemeasurable
/-- Finite independent variance gives finite independent mean distance. -/
theorem metricMeanDistance_ne_top_of_metricVariance_ne_top {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : metricVariance μ ν ≠ ∞) : metricMeanDistance μ ν ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) h)
    (metricMeanDistance_le_sqrt_metricVariance μ ν)
/-- The distance on the product is integrable exactly when the mean distance is finite. -/
theorem integrable_dist_prod_iff_metricMeanDistance_ne_top {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    (μ ν : Measure X) [SFinite ν] :
    Integrable (fun p : X × X => dist p.1 p.2) (μ.prod ν) ↔
      metricMeanDistance μ ν ≠ ∞ := by
  rw [Integrable, hasFiniteIntegral_iff_ofReal
    (Eventually.of_forall fun _ : X × X => dist_nonneg)]
  have hm : AEStronglyMeasurable (fun p : X × X => dist p.1 p.2) (μ.prod ν) :=
    measurable_dist.aestronglyMeasurable
  simp only [hm, true_and, ← edist_dist,
    ← metricMeanDistance_eq_lintegral_prod, lt_top_iff_ne_top]
/-- The real product integral agrees with the real conversion of the extended mean. -/
theorem metricMeanDistance_toReal_eq_integral_prod {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    (μ ν : Measure X) [SFinite ν] :
    (metricMeanDistance μ ν).toReal = ∫ p : X × X, dist p.1 p.2 ∂μ.prod ν := by
  rw [metricMeanDistance_eq_lintegral_prod,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => dist_nonneg)
      measurable_dist.aestronglyMeasurable]
  simp only [← edist_dist]
/-- A finite mean distance equals the actual iterated real distance integral. -/
theorem metricMeanDistance_toReal_eq_integral_integral {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    (μ ν : Measure X) [SFinite μ] [SFinite ν] (h : metricMeanDistance μ ν ≠ ∞) :
    (metricMeanDistance μ ν).toReal = ∫ x, ∫ y, dist x y ∂ν ∂μ := by
  rw [metricMeanDistance_toReal_eq_integral_prod]
  exact integral_prod _ ((integrable_dist_prod_iff_metricMeanDistance_ne_top μ ν).mpr h)

end MeasureTheory
