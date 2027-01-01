/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.Transport
import RicciFlow.MeasureTheory.WassersteinOne.IsometryAmbient
/-! # Backward-row limits for all terminal approximations -/
universe u v w
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory
  Set Filter TopologicalSpace Bamler
open scoped ENNReal NNReal Topology
namespace Bamler.MetricFlow
/-- A primal-W1 limit of backward rows is shared by EVERY actual terminal point sequence
approaching the same ambient point. No concentration or distinguished probability is needed. -/
theorem tendsto_mapped_kernel_of_point_approximation
    {I : ℕ → Set ℝ} (F : ∀ n, MetricFlow.{u} (I n))
    (s t : ∀ n, I n) (hst : ∀ n, s n ≤ t n)
    {Z W : Type v} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    [SeparableSpace Z] [CompleteSpace Z]
    [MetricSpace W]
    (f : ∀ n, (F n).Slice (s n) → Z) (hf : ∀ n, Isometry (f n))
    (g : ∀ n, (F n).Slice (t n) → W) (hg : ∀ n, Isometry (g n))
    (xn yn : ∀ n, (F n).Slice (t n)) {x : W}
    (hx : Tendsto (fun n => g n (xn n)) atTop (𝓝 x))
    (hy : Tendsto (fun n => g n (yn n)) atTop (𝓝 x))
    {ρ : ProbabilityMeasure Z}
    (hρ : Tendsto (fun n => wassersteinOnePrimal
      (((F n).kernelProbability (s n) (t n) (hst n) (xn n)).map (f n)) ρ) atTop (𝓝 0)) :
    Tendsto (fun n => wassersteinOnePrimal
      (((F n).kernelProbability (s n) (t n) (hst n) (yn n)).map (f n)) ρ) atTop (𝓝 0) := by
  have hxy : Tendsto (fun n => edist (g n (yn n)) (g n (xn n))) atTop (𝓝 0) := by
    simpa only [edist_self] using hy.edist hx
  have hb (n) : wassersteinOnePrimal
      (((F n).kernelProbability (s n) (t n) (hst n) (yn n)).map (f n))
      (((F n).kernelProbability (s n) (t n) (hst n) (xn n)).map (f n)) ≤
        edist (g n (yn n)) (g n (xn n)) := by
    rw [wassersteinOnePrimal_map_eq_of_complete_source _ _ (hf n), (hg n).edist_eq]
    exact (F n).wassersteinOnePrimal_kernel_le_edist _ _ _ _ _
  have hzero := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hxy
    (fun _ => bot_le) hb
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (show Tendsto (fun n => wassersteinOnePrimal
      (((F n).kernelProbability (s n) (t n) (hst n) (yn n)).map (f n))
      (((F n).kernelProbability (s n) (t n) (hst n) (xn n)).map (f n)) +
      wassersteinOnePrimal (((F n).kernelProbability (s n) (t n) (hst n) (xn n)).map (f n)) ρ)
      atTop (𝓝 0) from by simpa only [add_zero] using hzero.add hρ)
    (fun _ => bot_le)
  intro n
  exact wassersteinOnePrimal_triangle _ _ _
end Bamler.MetricFlow
