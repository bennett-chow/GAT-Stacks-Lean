/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.MetricMeanDistance.Kernel
import RicciFlow.MeasureTheory.WassersteinOne.MeanDistance
import RicciFlow.Bamler.MetricFlow.Transport
import RicciFlow.Bamler.MetricFlow.Concentration
/-! # Independent mean distance under backward heat evolution
These extended bounds do not require finite moments. They are the first
mean-distance inputs to journal Lemma 4.2.
-/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
universe u
namespace Bamler.MetricFlow
variable {I : Set ℝ}

/-- The independent kernel mean exceeds primal transport by at most the concentration error. -/
theorem metricMeanDistance_kernel_le_transport_add (F : MetricFlow.{u} I) {H : ℝ≥0}
    (hF : F.IsHConcentrated H) (s t : I) (hst : s ≤ t) (x y : F.Slice t) :
    metricMeanDistance (F.kernel s t hst x) (F.kernel s t hst y) ≤
      wassersteinOnePrimal (F.kernelProbability s t hst x) (F.kernelProbability s t hst y) +
        ENNReal.ofReal ((H : ℝ) * ((t : ℝ) - s)) ^ (1 / (2 : ℝ)) := by
  have hy := hF s t hst y y
  simp only [edist_self, zero_pow (by norm_num : (2 : ℕ) ≠ 0), zero_add] at hy
  exact (metricMeanDistance_le_wassersteinOnePrimal_add_sqrt_variance
    (F.kernelProbability s t hst x) (F.kernelProbability s t hst y)).trans
      (add_le_add le_rfl (ENNReal.rpow_le_rpow hy (by positivity)))
/-- Backward kernel means are bounded by terminal distance plus the concentration error. -/
theorem metricMeanDistance_kernel_le_edist_add (F : MetricFlow.{u} I) {H : ℝ≥0}
    (hF : F.IsHConcentrated H) (s t : I) (hst : s ≤ t) (x y : F.Slice t) :
    metricMeanDistance (F.kernel s t hst x) (F.kernel s t hst y) ≤
      edist x y + ENNReal.ofReal ((H : ℝ) * ((t : ℝ) - s)) ^ (1 / (2 : ℝ)) :=
  (F.metricMeanDistance_kernel_le_transport_add hF s t hst x y).trans
    (add_le_add (F.wassersteinOnePrimal_kernel_le_edist s t hst x y) le_rfl)
/-- Backward evolution increases independent mean distance by at most the concentration error. -/
theorem ConjugateHeatFlow.metricMeanDistance_le_add (F : MetricFlow.{u} I) {H : ℝ≥0}
    (hF : F.IsHConcentrated H) (μ ν : F.ConjugateHeatFlow) (s t : I) (hst : s ≤ t) :
    metricMeanDistance (μ.probability s : Measure (F.Slice s)) (ν.probability s) ≤
      metricMeanDistance (μ.probability t : Measure (F.Slice t)) (ν.probability t) +
        ENNReal.ofReal ((H : ℝ) * ((t : ℝ) - s)) ^ (1 / (2 : ℝ)) := by
  rw [μ.reproduction s t hst, ν.reproduction s t hst]
  exact metricMeanDistance_comp_kernel_le _ _ _ _
    (F.metricMeanDistance_kernel_le_edist_add hF s t hst)

end Bamler.MetricFlow
