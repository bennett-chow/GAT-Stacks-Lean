/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.TransportMixture
import RicciFlow.MeasureTheory.WassersteinOne.PrimalTopology
/-! # Transport-continuous backward mixtures and old-past reproduction -/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
universe u
namespace Bamler.MetricFlow
/-- Primal W1 convergence is preserved by an old backward kernel, along any filter. -/
theorem tendsto_wassersteinOnePrimal_kernel_comp
    {I : Set ℝ} (F : MetricFlow.{u} I) (s t : I) (hst : s ≤ t)
    {ι : Type*} {l : Filter ι}
    {μs : ι → ProbabilityMeasure (F.Slice t)} {μ : ProbabilityMeasure (F.Slice t)}
    (hμ : Tendsto (fun n => wassersteinOnePrimal (μs n) μ) l (𝓝 0)) :
    Tendsto (fun n => wassersteinOnePrimal
      (F.kernel s t hst ∘ₘ (μs n : Measure (F.Slice t))).toProbabilityMeasure
      (F.kernel s t hst ∘ₘ (μ : Measure (F.Slice t))).toProbabilityMeasure) l (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hμ
    (fun _ => bot_le) (fun n => F.wassersteinOnePrimal_comp_le s t hst (μs n) μ)

/-- Two actual limiting kernels reproduce through an old intermediate slice
when each source point has simultaneous original-point approximations for both rows.
No time convergence, concentration, support or moment hypothesis is needed. -/
theorem kernel_comp_of_point_approximations
    {I : Set ℝ} (F : MetricFlow.{u} I) (S R : I) (hSR : S ≤ R)
    {X : Type*} [MeasurableSpace X]
    (κS : Kernel X (F.Slice S)) (κR : Kernel X (F.Slice R))
    [IsMarkovKernel κS] [IsMarkovKernel κR]
    (happrox : ∀ x : X, ∃ (T : ℕ → I) (hRT : ∀ n, R ≤ T n)
      (y : ∀ n, F.Slice (T n)),
      Tendsto (fun n => wassersteinOnePrimal
        (F.kernelProbability S (T n) (hSR.trans (hRT n)) (y n))
        (κS x).toProbabilityMeasure) atTop (𝓝 0) ∧
      Tendsto (fun n => wassersteinOnePrimal
        (F.kernelProbability R (T n) (hRT n) (y n))
        (κR x).toProbabilityMeasure) atTop (𝓝 0)) :
    F.kernel S R hSR ∘ₖ κR = κS := by
  apply Kernel.ext
  intro x
  obtain ⟨T, hRT, y, hS, hR⟩ := happrox x
  have hm := F.tendsto_wassersteinOnePrimal_kernel_comp S R hSR hR
  have he (n : ℕ) :
      (F.kernel S R hSR ∘ₘ
        (F.kernelProbability R (T n) (hRT n) (y n) : Measure (F.Slice R))).toProbabilityMeasure =
        F.kernelProbability S (T n) (hSR.trans (hRT n)) (y n) := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [Measure.coe_toProbabilityMeasure, kernelProbability]
    change (F.kernel S R hSR ∘ₖ F.kernel R (T n) (hRT n)) (y n) = _
    rw [F.kernel_comp]
  simp only [he] at hm
  have hh := tendsto_nhds_unique (tendsto_of_wassersteinOnePrimal_tendsto_zero hm)
    (tendsto_of_wassersteinOnePrimal_tendsto_zero hS)
  exact congrArg (fun p : ProbabilityMeasure (F.Slice S) => (p : Measure (F.Slice S))) hh
end Bamler.MetricFlow
