/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.UniformGaussianEvents
import RicciFlow.MeasureTheory.Measure.MovingBallMass
/-! # Uniform event control for actual mapped backward rows -/
universe u v w
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory
  Set Filter TopologicalSpace Bamler
open scoped ENNReal NNReal Topology
namespace Bamler.MetricFlow
/-- Actual moving terminal points under weakly convergent terminal probabilities give
uniform event control for their backward rows in any earlier measurable ambient. -/
theorem eventually_uniform_mapped_kernel_event_control
    {I : ℕ → Set ℝ} (F : ∀ n, MetricFlow.{u} (I n))
    (μ : ∀ n, (F n).ConjugateHeatFlow) {s t : ℝ} (hst : s < t)
    (hs : ∀ n, s ∈ I n) (ht : ∀ n, t ∈ I n)
    {Z W : Type v} [MeasurableSpace Z] [MetricSpace W] [MeasurableSpace W] [BorelSpace W]
    (f : ∀ n, (F n).Slice ⟨s, hs n⟩ → Z) (hf : ∀ n, Measurable (f n))
    (g : ∀ n, (F n).Slice ⟨t, ht n⟩ → W) (hg : ∀ n, Isometry (g n))
    {ν : ProbabilityMeasure W}
    (hμ : Tendsto (fun n => ((μ n).probability ⟨t, ht n⟩).map (g n)) atTop (𝓝 ν))
    (xn : ∀ n, (F n).Slice ⟨t, ht n⟩) {x : W}
    (hx : Tendsto (fun n => g n (xn n)) atTop (𝓝 x)) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ≥0∞, 0 < δ ∧ ∀ᶠ n in atTop,
      ∀ A : Set Z, MeasurableSet A →
        (((μ n).probability ⟨s, hs n⟩).map (f n) : Measure Z) A < δ →
        (((F n).kernelProbability ⟨s, hs n⟩ ⟨t, ht n⟩ hst.le (xn n)).map (f n) :
          Measure Z) A ≤ ENNReal.ofReal ε := by
  obtain ⟨R, hR, hball⟩ := exists_pos_eventually_lt_moving_ball hμ hx
    (a := 1 / 2) (by norm_num)
  have hb : ∀ᶠ n in atTop, (1 / 2 : ℝ≥0∞) ≤
      ((μ n).probability ⟨t, ht n⟩ : Measure ((F n).Slice ⟨t, ht n⟩))
        (Metric.ball (xn n) R) := by
    filter_upwards [hball] with n hn
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply
      (hg n).continuous.measurable Metric.isOpen_ball.measurableSet] at hn
    have heq : g n ⁻¹' Metric.ball (g n (xn n)) R = Metric.ball (xn n) R := by
      ext y
      simp only [mem_preimage, Metric.mem_ball, (hg n).dist_eq]
    rw [heq] at hn
    exact hn.le
  have hc := eventually_uniform_kernel_event_control atTop I F
    (fun n => ⟨s, hs n⟩) (fun n => ⟨t, ht n⟩) (fun _ => hst)
    (fun n => (μ n).probability ⟨t, ht n⟩) xn hR.le (sub_pos.mpr hst)
    (Eventually.of_forall fun _ => le_rfl) (by norm_num : (0 : ℝ≥0∞) < 1 / 2) hb
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := hc ε hε
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hd] with n hn
  intro A hA hsmall
  rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply (hf n) hA] at hsmall ⊢
  rw [(μ n).reproduction ⟨s, hs n⟩ ⟨t, ht n⟩ hst.le] at hsmall
  exact hn (f n ⁻¹' A) (hf n hA) hsmall


end Bamler.MetricFlow
