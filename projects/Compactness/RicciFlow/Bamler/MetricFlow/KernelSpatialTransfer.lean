/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.KernelTransportMeasurability
import RicciFlow.MeasureTheory.WassersteinOne.KernelAmbientCost
import RicciFlow.MeasureTheory.WassersteinOne.KernelSourceCost
/-! # Averaged original row costs through actual spatial embeddings -/
universe u v w q a
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
namespace Bamler.MetricFlow
/-- Transport between two earlier embedded rows based at the SAME original
terminal point is measurable, in arbitrary Borel metric ambients. -/
theorem measurable_wassersteinOnePrimal_mapped_rows_same_terminal
    {I : Set ℝ} (F : MetricFlow.{u} I) (s r T : I) (hsT : s ≤ T) (hrT : r ≤ T)
    {Z : Type v} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (i : F.Slice s → Z) (j : F.Slice r → Z) (hi : Isometry i) (hj : Isometry j) :
    Measurable (fun y : F.Slice T => wassersteinOnePrimal
      ((F.kernelProbability s T hsT y).map i) ((F.kernelProbability r T hrT y).map j)) := by
  have hc : Continuous (fun y : F.Slice T =>
      (F.kernelProbability s T hsT y, F.kernelProbability r T hrT y)) :=
    (F.continuous_kernelProbability s T hsT).prodMk (F.continuous_kernelProbability r T hrT)
  exact ((lowerSemicontinuous_wassersteinOnePrimal_map_of_isometries hi hj).comp hc).measurable
/-- Exact journal display7.7: the average change of earlier embedded backward
rows is bounded by the actual canonical spatial coupling cost at the earlier
pair of times. All intermediate kernels are the original flow kernels. -/
theorem ConjugateHeatFlow.lintegral_wassersteinOnePrimal_rows_le_spatial_cost
    {I : Set ℝ} (F : MetricFlow.{u} I) (μ : F.ConjugateHeatFlow)
    (s r T : I) (hsr : s ≤ r) (hrT : r ≤ T)
    {Z : Type v} [MetricSpace Z]
    [MeasurableSpace Z] [BorelSpace Z]
    (i : F.Slice s → Z) (j : F.Slice r → Z) (hi : Isometry i) (hj : Isometry j) :
    (∫⁻ y, wassersteinOnePrimal
      ((F.kernelProbability s T (hsr.trans hrT) y).map i)
      ((F.kernelProbability r T hrT y).map j) ∂(μ.probability T : Measure (F.Slice T))) ≤
      ∫⁻ z, ∫⁻ x, edist (i x) (j z) ∂F.kernel s r hsr z
        ∂(μ.probability r : Measure (F.Slice r)) := by
  have hp (y : F.Slice T) := wassersteinOnePrimal_map_le_kernel_cost_of_separable_domain
    (F.kernelProbability s T (hsr.trans hrT) y) (F.kernelProbability r T hrT y)
    (F.kernel s r hsr) (by
      change F.kernel s T (hsr.trans hrT) y =
        (F.kernel s r hsr ∘ₖ F.kernel r T hrT) y
      rw [F.kernel_comp]) hi hj
  have hm : Measurable (fun z => ∫⁻ x, edist (i x) (j z) ∂F.kernel s r hsr z) := by
    exact ((hi.continuous.comp continuous_snd).edist
      (hj.continuous.comp continuous_fst)).measurable.lintegral_kernel_prod_right
  apply (lintegral_mono hp).trans_eq
  rw [μ.reproduction r T hrT]
  exact (Measure.lintegral_bind (F.kernel r T hrT).aemeasurable hm.aemeasurable).symm
end Bamler.MetricFlow
