/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.KernelLimitComposition
/-! # Extending weak limiting kernels through a later old terminal time -/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
universe u
namespace Bamler.MetricFlow
/-- A weak limit of old point kernels at an intermediate time gives the weak
limit at every later old terminal point by composition with the old kernel. -/
theorem tendsto_kernelProbability_map_comp_limit
    {I : Set ℝ} (F : MetricFlow.{u} I)
    {S T : I} (hST : S ≤ T) (r : ℕ → I) (hrS : ∀ n, r n ≤ S)
    {Z : Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (i : ∀ n, F.Slice (r n) → Z) (hi : ∀ n, Measurable (i n))
    (κS : Kernel (F.Slice S) Z) [IsMarkovKernel κS]
    (hS : ∀ x, Tendsto (fun n =>
      (F.kernelProbability (r n) S (hrS n) x).map (i n)) atTop
      (𝓝 (κS x).toProbabilityMeasure))
    (x : F.Slice T) :
    Tendsto (fun n => (F.kernelProbability (r n) T ((hrS n).trans hST) x).map (i n)) atTop
      (𝓝 ((κS ∘ₖ F.kernel S T hST) x).toProbabilityMeasure) := by
  let K (n : ℕ) : Kernel (F.Slice S) Z := (F.kernel (r n) S (hrS n)).map (i n)
  have : ∀ n, IsMarkovKernel (K n) := fun n => Kernel.IsMarkovKernel.map _ (hi n)
  have hK (x : F.Slice S) : Tendsto (fun n => (K n x).toProbabilityMeasure) atTop
      (𝓝 (κS x).toProbabilityMeasure) := by
    have he (n : ℕ) : (K n x).toProbabilityMeasure =
        (F.kernelProbability (r n) S (hrS n) x).map (i n) := by
      apply ProbabilityMeasure.toMeasure_injective
      simp only [K, Kernel.map_apply _ (hi n), Measure.coe_toProbabilityMeasure,
        ProbabilityMeasure.toMeasure_map, kernelProbability]
    simpa only [he] using hS x
  have hm := Kernel.tendsto_comp_toProbabilityMeasure_of_row_tendsto hK
    (F.kernel S T hST x)
  have he (n : ℕ) : (K n ∘ₘ F.kernel S T hST x).toProbabilityMeasure =
      (F.kernelProbability (r n) T ((hrS n).trans hST) x).map (i n) := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [Measure.coe_toProbabilityMeasure, ProbabilityMeasure.toMeasure_map,
      kernelProbability]
    rw [← Measure.map_comp _ _ (hi n)]
    change ((F.kernel (r n) S (hrS n) ∘ₖ F.kernel S T hST) x).map (i n) = _
    rw [F.kernel_comp]
  simpa only [he, Kernel.comp_apply] using hm
end Bamler.MetricFlow
