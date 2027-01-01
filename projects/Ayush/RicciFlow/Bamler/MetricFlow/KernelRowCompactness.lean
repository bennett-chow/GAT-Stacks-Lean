/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.KernelUniformEvents
import RicciFlow.Bamler.MetricFlow.Concentration
import RicciFlow.MeasureTheory.Measure.UniformEventControl
import RicciFlow.MeasureTheory.Measure.TightSubsequence
import RicciFlow.MeasureTheory.MetricVariance.Isometry
import RicciFlow.MeasureTheory.WassersteinOne.WeakConvergence
/-! # Actual supported subsequential limits of backward rows -/
universe u v w
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory
  Set Filter TopologicalSpace Bamler
open scoped ENNReal NNReal Topology
namespace Bamler.MetricFlow
/-- Tightness of actual mapped backward rows follows from weak convergence of the
earlier and terminal distinguished probabilities and convergence of the terminal
points. No concentration or moment bound is needed for this tightness conclusion. -/
theorem isTightMeasureSet_mapped_kernel_rows
    {I : ℕ → Set ℝ} (F : ∀ n, MetricFlow.{u} (I n))
    (μ : ∀ n, (F n).ConjugateHeatFlow) {s t : ℝ} (hst : s < t)
    (hs : ∀ n, s ∈ I n) (ht : ∀ n, t ∈ I n)
    {Z W : Type v} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    [SeparableSpace Z] [CompleteSpace Z]
    [MetricSpace W] [MeasurableSpace W] [BorelSpace W]
    (f : ∀ n, (F n).Slice ⟨s, hs n⟩ → Z) (hf : ∀ n, Isometry (f n))
    (g : ∀ n, (F n).Slice ⟨t, ht n⟩ → W) (hg : ∀ n, Isometry (g n))
    {μs : ProbabilityMeasure Z} {μt : ProbabilityMeasure W}
    (hμs : Tendsto (fun n => ((μ n).probability ⟨s, hs n⟩).map (f n)) atTop (𝓝 μs))
    (hμt : Tendsto (fun n => ((μ n).probability ⟨t, ht n⟩).map (g n)) atTop (𝓝 μt))
    (xn : ∀ n, (F n).Slice ⟨t, ht n⟩) {x : W}
    (hx : Tendsto (fun n => g n (xn n)) atTop (𝓝 x)) :
    IsTightMeasureSet (range fun n =>
      (((F n).kernelProbability ⟨s, hs n⟩ ⟨t, ht n⟩ hst.le (xn n)).map (f n) : Measure Z)) := by
  exact isTightMeasureSet_of_eventually_uniform_event_control
    (fun n => ((μ n).probability ⟨s, hs n⟩).map (f n)) _
    (isTightMeasureSet_range_of_tendsto hμs)
    (eventually_uniform_mapped_kernel_event_control F μ hst hs ht f
      (fun n => (hf n).continuous.measurable) g hg hμt xn hx)

/-- The actual backward rows of a concentrated sequence have an actual supported
primal-W1 convergent subsequence when its earlier and terminal probabilities converge weakly. -/
theorem exists_subseq_supported_kernel_limit
    {I : ℕ → Set ℝ} (F : ∀ n, MetricFlow.{u} (I n))
    (μ : ∀ n, (F n).ConjugateHeatFlow) {s t : ℝ} (hst : s < t)
    (hs : ∀ n, s ∈ I n) (ht : ∀ n, t ∈ I n) {H : NNReal}
    (hH : ∀ n, (F n).IsHConcentrated H)
    {Z W : Type v} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    [SeparableSpace Z] [CompleteSpace Z]
    [MetricSpace W] [MeasurableSpace W] [BorelSpace W]
    (f : ∀ n, (F n).Slice ⟨s, hs n⟩ → Z) (hf : ∀ n, Isometry (f n))
    (g : ∀ n, (F n).Slice ⟨t, ht n⟩ → W) (hg : ∀ n, Isometry (g n))
    {μs : ProbabilityMeasure Z} {μt : ProbabilityMeasure W}
    (hμs : Tendsto (fun n => ((μ n).probability ⟨s, hs n⟩).map (f n)) atTop (𝓝 μs))
    (hμt : Tendsto (fun n => ((μ n).probability ⟨t, ht n⟩).map (g n)) atTop (𝓝 μt))
    (xn : ∀ n, (F n).Slice ⟨t, ht n⟩) {x : W}
    (hx : Tendsto (fun n => g n (xn n)) atTop (𝓝 x)) :
    ∃ κ : ℕ → ℕ, StrictMono κ ∧ ∃ ρ : ProbabilityMeasure Z,
      (ρ : Measure Z).support ⊆ (μs : Measure Z).support ∧
      Tendsto (fun n => ((F (κ n)).kernelProbability ⟨s, hs (κ n)⟩
        ⟨t, ht (κ n)⟩ hst.le (xn (κ n))).map (f (κ n))) atTop (𝓝 ρ) ∧
      Tendsto (fun n => wassersteinOnePrimal
        (((F (κ n)).kernelProbability ⟨s, hs (κ n)⟩
          ⟨t, ht (κ n)⟩ hst.le (xn (κ n))).map (f (κ n))) ρ) atTop (𝓝 0) := by
  let η := fun n => ((μ n).probability ⟨s, hs n⟩).map (f n)
  let q := fun n => ((F n).kernelProbability ⟨s, hs n⟩ ⟨t, ht n⟩ hst.le (xn n)).map (f n)
  have hc := eventually_uniform_mapped_kernel_event_control F μ hst hs ht f
    (fun n => (hf n).continuous.measurable) g hg hμt xn hx
  have hT := isTightMeasureSet_of_eventually_uniform_event_control η q
    (isTightMeasureSet_range_of_tendsto hμs) hc
  obtain ⟨ρ, κ, hκ, hρ⟩ := tendsto_subseq_of_isTightMeasureSet q hT
  have hsub : (ρ : Measure Z).support ⊆ (μs : Measure Z).support := by
    apply support_subset_of_tendsto_of_eventually_uniform_event_control
      (η ∘ κ) (q ∘ κ) (hμs.comp hκ.tendsto_atTop) hρ
    intro ε hε
    obtain ⟨δ, hδ, hd⟩ := hc ε hε
    exact ⟨δ, hδ, hκ.tendsto_atTop.eventually hd⟩
  let B : NNReal := ⟨(H : ℝ) * (t-s), mul_nonneg H.property (sub_nonneg.mpr hst.le)⟩
  have hv (n : ℕ) : metricVariance (q n : Measure Z) (q n : Measure Z) ≤ (B : ℝ≥0∞) := by
    dsimp [q]
    rw [metricVariance_map_isometry _ _ (hf n)]
    have hB : ENNReal.ofReal ((H : ℝ) * (t-s)) = (B : ℝ≥0∞) := by
      change ENNReal.ofReal (B : ℝ) = (B : ℝ≥0∞)
      exact ENNReal.ofReal_coe_nnreal
    rw [← hB]
    simpa only [kernelProbability, Measure.coe_toProbabilityMeasure, edist_self,
      zero_pow (by decide : 2 ≠ 0), zero_add] using
      hH n ⟨s, hs n⟩ ⟨t, ht n⟩ hst.le (xn n) (xn n)
  exact ⟨κ, hκ, ρ, hsub, hρ,
    tendsto_wassersteinOnePrimal_of_tendsto_of_bounded_metricVariance hρ
      (Eventually.of_forall fun n => hv (κ n))⟩
end Bamler.MetricFlow
