/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.GoodSetSelection
import RicciFlow.Bamler.MetricFlow.AmbientCostTransfer
import RicciFlow.MeasureTheory.GromovWassersteinOne.AmbientCoupling
/-! # One ambient family before all tested conjugate heat flows
Closed good sets from the reference flow select actual complete separable
common ambients. Their canonical coupling costs vanish for every tested flow
on the same time domain with the appropriate support inclusion.
-/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
  Bamler
open scoped ENNReal NNReal Topology
universe u v
namespace Bamler.MetricFlow
variable {I : Set ℝ}
/-- One ambient family from eventual mass bounds and vanishing mean gaps,
without a reference slice at the limiting time. The choice precedes all tested
probability flows. -/
theorem ConjugateHeatFlow.exists_ambient_family_of_mass_bound
    {I : Set ℝ} (F : MetricFlow.{u} I) {H : ℝ≥0} (hF : F.IsHConcentrated H)
    (ν : F.ConjugateHeatFlow)
    {ι : Type v} (l : Filter ι) (s t : ι → I) (hst : ∀ i, s i ≤ t i)
    (hfin : ∀ᶠ i in l, metricMeanDistance
      (ν.probability (t i) : Measure (F.Slice (t i))) (ν.probability (t i)) ≠ ∞)
    (hmass : ∀ ζ : ℝ, 0 < ζ → ζ ≤ 1 → ∃ a : Ioo (0 : ℝ) 1, ∀ᶠ i in l,
      ENNReal.ofReal (a : ℝ) ≤ Compactness.massDistribution (ν.probability (t i)) 1 ζ)
    (hgap : Tendsto (fun i => (t i : ℝ) - s i) l (𝓝 0))
    (hmean : Tendsto (fun i =>
      (metricMeanDistance (ν.probability (t i) : Measure (F.Slice (t i)))
        (ν.probability (t i))).toReal -
      (metricMeanDistance (ν.probability (s i) : Measure (F.Slice (s i)))
        (ν.probability (s i))).toReal) l (𝓝 0))
    (e : ι → ℝ≥0∞) (he : ∀ i, e i ≠ 0) (he0 : Tendsto e l (𝓝 0)) :
    ∃ δ : ι → ℝ, (∀ i, 0 < δ i) ∧ Tendsto δ l (𝓝 0) ∧
      ∃ W : ∀ i, Set (F.Slice (t i)),
        (∀ i, IsClosed (W i) ∧
          (ν.probability (t i) : Measure (F.Slice (t i))) (W i)ᶜ ≤ ENNReal.ofReal (δ i)) ∧
        ∃ e : ∀ i, Metric.CommonEmbedding (F.Slice (s i)) (F.Slice (t i)),
          ∀ i x y, y ∈ W i → ENNReal.ofReal (dist ((e i).left x) ((e i).right y)) ≤
            wassersteinOnePrimal (Measure.dirac x).toProbabilityMeasure
              (F.kernelProbability (s i) (t i) (hst i) y) + ENNReal.ofReal (δ i) := by
  obtain ⟨δ, hδ, hδ0, W, hW⟩ :=
    ν.exists_good_sets_tendsto_zero_of_mass_bound
      F hF l s t hst hfin hmass hgap hmean e he he0
  have hchoose : ∀ i, ∃ e : Metric.CommonEmbedding (F.Slice (s i)) (F.Slice (t i)),
      ∀ x y, y ∈ W i → ENNReal.ofReal (dist (e.left x) (e.right y)) ≤
        wassersteinOnePrimal (Measure.dirac x).toProbabilityMeasure
          (F.kernelProbability (s i) (t i) (hst i) y) + ENNReal.ofReal (δ i) := by
    intro i
    obtain ⟨Z, mZ, f, g, hf, hg, hc⟩ := F.exists_kernel_ambient
      (s i) (t i) (hst i) (hW i).2.1 (hδ i) (hW i).2.2.2
    exact ⟨Metric.CommonEmbedding.ofIsometries hf hg, hc⟩
  choose a ha using hchoose
  exact ⟨δ, hδ, hδ0, W, fun i => ⟨(hW i).1, (hW i).2.2.1⟩, a, ha⟩

/-- Select one ambient family, with closed reference good sets and positive errors
tending to zero. This choice precedes any second conjugate heat flow. -/
theorem ConjugateHeatFlow.exists_ambient_family_of_mean_gap
    (F : MetricFlow.{u} I) {H : ℝ≥0} (hF : F.IsHConcentrated H)
    (ν : F.ConjugateHeatFlow) (t₀ : I)
    (hfin : ∀ T, metricVariance (ν.probability T : Measure (F.Slice T))
      (ν.probability T) ≠ ∞)
    {ι : Type v} (l : Filter ι) (s t : ι → I) (hst : ∀ i, s i ≤ t i)
    (hs : Tendsto (fun i => (s i : ℝ)) l (𝓝 (t₀ : ℝ)))
    (ht : Tendsto (fun i => (t i : ℝ)) l (𝓝 (t₀ : ℝ)))
    (hge : ∀ᶠ i in l, t₀ ≤ t i)
    (hmean : Tendsto (fun i =>
      (metricMeanDistance (ν.probability (t i) : Measure (F.Slice (t i)))
        (ν.probability (t i))).toReal -
      (metricMeanDistance (ν.probability (s i) : Measure (F.Slice (s i)))
        (ν.probability (s i))).toReal) l (𝓝 0))
    (e : ι → ℝ≥0∞) (he : ∀ i, e i ≠ 0) (he0 : Tendsto e l (𝓝 0)) :
    ∃ δ : ι → ℝ, (∀ i, 0 < δ i) ∧ Tendsto δ l (𝓝 0) ∧
      ∃ W : ∀ i, Set (F.Slice (t i)),
        (∀ i, IsClosed (W i) ∧
          (ν.probability (t i) : Measure (F.Slice (t i))) (W i)ᶜ ≤ ENNReal.ofReal (δ i)) ∧
        ∃ e : ∀ i, Metric.CommonEmbedding (F.Slice (s i)) (F.Slice (t i)),
          ∀ i x y, y ∈ W i → ENNReal.ofReal (dist ((e i).left x) ((e i).right y)) ≤
            wassersteinOnePrimal (Measure.dirac x).toProbabilityMeasure
              (F.kernelProbability (s i) (t i) (hst i) y) + ENNReal.ofReal (δ i) := by
  exact ν.exists_ambient_family_of_mass_bound F hF l s t hst
    (Eventually.of_forall fun i =>
      metricMeanDistance_ne_top_of_metricVariance_ne_top _ _ (hfin (t i)))
    (fun ζ hζ hζ1 => ν.eventually_massDistribution_pos_of_tendsto_from_future
      F hF t₀ hζ hζ1 hfin l t ht hge)
    (by simpa only [sub_self] using ht.sub hs) hmean e he he0

end Bamler.MetricFlow

namespace Bamler.MetricFlow
variable {I : Set ℝ}
/-- One ambient family works for every finite-variance conjugate heat flow whose
support at the reference time is contained in that of the reference flow. -/
theorem ConjugateHeatFlow.exists_ambient_family_tendsto_cost_forall
    (F : MetricFlow.{u} I) {H : ℝ≥0} (hF : F.IsHConcentrated H)
    (ν : F.ConjugateHeatFlow) (t₀ : I)
    (hfin : ∀ T, metricVariance (ν.probability T : Measure (F.Slice T))
      (ν.probability T) ≠ ∞)
    {ι : Type v} (l : Filter ι) (s t : ι → I) (hst : ∀ i, s i ≤ t i)
    (hs : Tendsto (fun i => (s i : ℝ)) l (𝓝 (t₀ : ℝ)))
    (ht : Tendsto (fun i => (t i : ℝ)) l (𝓝 (t₀ : ℝ)))
    (hge : ∀ᶠ i in l, t₀ ≤ t i)
    (hmean : Tendsto (fun i =>
      (metricMeanDistance (ν.probability (t i) : Measure (F.Slice (t i)))
        (ν.probability (t i))).toReal -
      (metricMeanDistance (ν.probability (s i) : Measure (F.Slice (s i)))
        (ν.probability (s i))).toReal) l (𝓝 0))
    (e : ι → ℝ≥0∞) (he : ∀ i, e i ≠ 0) (he0 : Tendsto e l (𝓝 0)) :
    ∃ a : ∀ i, Metric.CommonEmbedding (F.Slice (s i)) (F.Slice (t i)),
      ∀ μ : F.ConjugateHeatFlow,
        (∀ T, metricVariance (μ.probability T : Measure (F.Slice T))
          (μ.probability T) ≠ ∞) →
        (μ.probability t₀ : Measure (F.Slice t₀)).support ⊆
          (ν.probability t₀ : Measure (F.Slice t₀)).support →
        Tendsto (fun i => ∫⁻ p, edist ((a i).left p.1) ((a i).right p.2)
          ∂μ.backwardCoupling F (s i) (t i) (hst i)) l (𝓝 0) := by
  obtain ⟨δ, _, hδ0, W, hW, a, ha⟩ :=
    ν.exists_ambient_family_of_mean_gap F hF t₀ hfin l s t hst hs ht hge hmean e he he0
  exact ⟨a, fun μ hμfin hsupport =>
    ν.tendsto_ambient_cost_of_reference_good_sets F hF μ t₀ hμfin hsupport
      l s t hst hs ht hge δ hδ0 W (fun i => (hW i).1) (fun i => (hW i).2) a ha⟩
end Bamler.MetricFlow
