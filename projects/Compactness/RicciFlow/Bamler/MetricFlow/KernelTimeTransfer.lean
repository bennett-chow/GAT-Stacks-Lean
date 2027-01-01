/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.KernelTransportMeasurability
import RicciFlow.Bamler.MetricFlow.Transport
import RicciFlow.Bamler.MetricFlow.Concentration
import RicciFlow.MeasureTheory.WassersteinOne.Mixture
import RicciFlow.MeasureTheory.WassersteinOne.DiracMean
/-! # Original backward row transport across terminal times -/
universe u v w q a
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
namespace Bamler.MetricFlow
/-- Row transport to a fixed original backward kernel is measurable in its
original terminal point, including different terminal times and equal-time rows. -/
theorem measurable_wassersteinOnePrimal_kernel_to_kernel
    {I : Set ℝ} (F : MetricFlow.{u} I) (s t T : I) (hst : s ≤ t) (hsT : s ≤ T)
    (x : F.Slice T) : Measurable (fun y : F.Slice t =>
      wassersteinOnePrimal (F.kernelProbability s t hst y)
        (F.kernelProbability s T hsT x)) := by
  have hc : Continuous (fun y : F.Slice t =>
      (F.kernelProbability s t hst y, F.kernelProbability s T hsT x)) :=
    (F.continuous_kernelProbability s t hst).prodMk continuous_const
  exact (lowerSemicontinuous_wassersteinOnePrimal.comp hc).measurable
/-- An original row and the row based at a later point are controlled by the
point-to-kernel transport at their common intermediate time. -/
theorem wassersteinOnePrimal_kernel_le_dirac_intermediate
    {I : Set ℝ} (F : MetricFlow.{u} I) (s t T : I) (hst : s ≤ t) (htT : t ≤ T)
    (x : F.Slice t) (y : F.Slice T) :
    wassersteinOnePrimal (F.kernelProbability s t hst x)
      (F.kernelProbability s T (hst.trans htT) y) ≤
      wassersteinOnePrimal (Measure.dirac x).toProbabilityMeasure
        (F.kernelProbability t T htT y) := by
  have he : (F.kernel s t hst ∘ₘ F.kernel t T htT y).toProbabilityMeasure =
      F.kernelProbability s T (hst.trans htT) y := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [Measure.coe_toProbabilityMeasure, kernelProbability]
    change (F.kernel s t hst ∘ₖ F.kernel t T htT) y = _
    rw [F.kernel_comp]
  have hb := wassersteinOnePrimal_comp_le_lintegral (F.kernelProbability s t hst x)
    (F.kernelProbability t T htT y) (F.kernel s t hst)
  change wassersteinOnePrimal (F.kernelProbability s t hst x)
    (F.kernel s t hst ∘ₘ F.kernel t T htT y).toProbabilityMeasure ≤ _ at hb
  rw [he] at hb
  rw [wassersteinOnePrimal_dirac]
  exact hb.trans (lintegral_mono (fun z => F.wassersteinOnePrimal_kernel_le_edist s t hst x z))
/-- Exact journal display7.6: averaging the original backward-row change against
the actual intermediate backward kernel costs at most sqrt(H*(T-t)). -/
theorem lintegral_wassersteinOnePrimal_kernel_le_sqrt_time
    {I : Set ℝ} (F : MetricFlow.{u} I) {H : NNReal} (hH : F.IsHConcentrated H)
    (s t T : I) (hst : s ≤ t) (htT : t ≤ T) (y : F.Slice T) :
    (∫⁻ x, wassersteinOnePrimal (F.kernelProbability s t hst x)
      (F.kernelProbability s T (hst.trans htT) y) ∂F.kernel t T htT y) ≤
      ENNReal.ofReal ((H : ℝ) * ((T : ℝ) - t)) ^ (1 / (2 : ℝ)) := by
  calc
    _ ≤ ∫⁻ x, wassersteinOnePrimal (Measure.dirac x).toProbabilityMeasure
        (F.kernelProbability t T htT y) ∂F.kernel t T htT y :=
      lintegral_mono (fun x =>
        F.wassersteinOnePrimal_kernel_le_dirac_intermediate s t T hst htT x y)
    _ = metricMeanDistance (F.kernel t T htT y) (F.kernel t T htT y) :=
      lintegral_wassersteinOnePrimal_dirac_left _ _
    _ ≤ metricVariance (F.kernel t T htT y) (F.kernel t T htT y) ^ (1 / (2 : ℝ)) :=
      metricMeanDistance_le_sqrt_metricVariance _ _
    _ ≤ _ := by
      apply ENNReal.rpow_le_rpow _ (by positivity)
      simpa only [edist_self, zero_pow (by decide : 2 ≠ 0), zero_add] using hH t T htT y y
end Bamler.MetricFlow
