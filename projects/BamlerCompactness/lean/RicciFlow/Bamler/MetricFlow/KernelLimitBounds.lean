/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.FutureKernelVariance
import RicciFlow.Bamler.MetricFlow.Transport
import RicciFlow.MeasureTheory.WassersteinOne.WeakConvergence
import RicciFlow.MeasureTheory.WassersteinOne.Space
/-! # Transport and concentration of weak point-kernel limits
The old concentration bound and isometric variance invariance upgrade weak
convergence to primal W1. Closedness preserves spatial nonexpansiveness.
-/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
universe u
namespace Bamler.MetricFlow
/-- Weak point-kernel limits above a lower time bound converge in primal W1,
are spatially nonexpansive, and retain the original sharp H concentration bound. -/
theorem kernel_limit_transport_bounds
    {I : Set ℝ} (F : MetricFlow.{u} I) {H : ℝ≥0} (hF : F.IsHConcentrated H)
    (T : I) (r : ℕ → I) (hrT : ∀ n, r n ≤ T) {a : ℝ} (ha : ∀ n, a ≤ (r n : ℝ))
    {Z : Type*} [MetricSpace Z] [CompleteSpace Z] [SecondCountableTopology Z]
    [MeasurableSpace Z] [BorelSpace Z]
    (i : ∀ n, F.Slice (r n) → Z) (hi : ∀ n, Isometry (i n))
    (κ : Kernel (F.Slice T) Z) [IsMarkovKernel κ]
    (hκ : ∀ x, Tendsto (fun n =>
      (F.kernelProbability (r n) T (hrT n) x).map (i n)) atTop
      (𝓝 (κ x).toProbabilityMeasure)) :
    (∀ x, Tendsto (fun n => wassersteinOnePrimal
      ((F.kernelProbability (r n) T (hrT n) x).map (i n)) (κ x).toProbabilityMeasure)
      atTop (𝓝 0)) ∧
    LipschitzWith 1 (fun x => WassersteinOne.ofProbabilityMeasure (κ x).toProbabilityMeasure) ∧
    ∀ x y, metricVariance (κ x) (κ y) ≤
      edist x y ^ 2 + ENNReal.ofReal ((H : ℝ) * ((T : ℝ) - a)) := by
  have haT : a ≤ (T : ℝ) := (ha 0).trans (hrT 0)
  let C : ℝ≥0 := ⟨(H : ℝ) * ((T : ℝ) - a),
    mul_nonneg H.coe_nonneg (sub_nonneg.mpr haT)⟩
  have hW (x : F.Slice T) : Tendsto (fun n => wassersteinOnePrimal
      ((F.kernelProbability (r n) T (hrT n) x).map (i n)) (κ x).toProbabilityMeasure)
      atTop (𝓝 0) := by
    apply tendsto_wassersteinOnePrimal_of_tendsto_of_bounded_metricVariance (hκ x) (C := C)
    apply Eventually.of_forall
    intro n
    simp only [ProbabilityMeasure.toMeasure_map]
    rw [metricVariance_map_isometry _ _ (hi n)]
    calc
      _ ≤ ENNReal.ofReal ((H : ℝ) * ((T : ℝ) - (r n : ℝ))) := by
        simpa only [kernelProbability, Measure.coe_toProbabilityMeasure, edist_self,
          zero_pow (by norm_num : 2 ≠ 0), zero_add] using
          hF (r n) T (hrT n) x x
      _ ≤ ENNReal.ofReal ((H : ℝ) * ((T : ℝ) - a)) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
          (sub_le_sub_left (ha n) (T : ℝ)) H.coe_nonneg)
      _ = (C : ℝ≥0∞) := by
        change ENNReal.ofReal (C : ℝ) = (C : ℝ≥0∞)
        exact ENNReal.ofReal_coe_nnreal
  refine ⟨hW, ?_, fun x y => F.metricVariance_of_kernel_limits_le hF T r hrT ha i hi
    x y (κ x).toProbabilityMeasure (κ y).toProbabilityMeasure (hκ x) (hκ y)⟩
  apply (isClosed_setOfPred_lipschitzWith 1).mem_of_tendsto
    (tendsto_pi_nhds.mpr (fun x => tendsto_iff_edist_tendsto_0.mpr (hW x)))
  apply Eventually.of_forall
  intro n x y
  change wassersteinOnePrimal
    ((F.kernelProbability (r n) T (hrT n) x).map (i n))
    ((F.kernelProbability (r n) T (hrT n) y).map (i n)) ≤ (1 : ℝ≥0∞) * edist x y
  exact (wassersteinOnePrimal_map_le _ _ (hi n).lipschitzWith).trans
    (mul_le_mul le_rfl (F.wassersteinOnePrimal_kernel_le_edist (r n) T (hrT n) x y)
      bot_le bot_le)
end Bamler.MetricFlow
