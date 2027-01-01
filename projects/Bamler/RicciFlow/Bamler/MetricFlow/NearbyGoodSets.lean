/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.MassDistributionLocal
import RicciFlow.Bamler.MetricFlow.ClosedGoodSet
/-! # Vanishing exceptional mass and transport gap near a continuity time -/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
  Bamler
open scoped ENNReal NNReal Topology
universe u v
namespace Bamler.MetricFlow
variable {I : Set ℝ}
/-- Eventual mass-distribution bounds and vanishing time and mean gaps produce
closed good sets. The limiting time need not already belong to the flow. -/
theorem ConjugateHeatFlow.eventually_exists_closed_good_set_transportGap_of_mass_bound
    (F : MetricFlow.{u} I) {H : ℝ≥0} (hF : F.IsHConcentrated H)
    (μ : F.ConjugateHeatFlow)
    {ι : Type v} (l : Filter ι) (s t : ι → I) (hst : ∀ i, s i ≤ t i)
    (hfin : ∀ᶠ i in l, metricMeanDistance
      (μ.probability (t i) : Measure (F.Slice (t i))) (μ.probability (t i)) ≠ ∞)
    (hmass : ∀ ζ : ℝ, 0 < ζ → ζ ≤ 1 → ∃ a : Ioo (0 : ℝ) 1, ∀ᶠ i in l,
      ENNReal.ofReal (a : ℝ) ≤ Compactness.massDistribution (μ.probability (t i)) 1 ζ)
    (hgap : Tendsto (fun i => (t i : ℝ) - s i) l (𝓝 0))
    (hmean : Tendsto (fun i =>
      (metricMeanDistance (μ.probability (t i) : Measure (F.Slice (t i)))
        (μ.probability (t i))).toReal -
      (metricMeanDistance (μ.probability (s i) : Measure (F.Slice (s i)))
        (μ.probability (s i))).toReal) l (𝓝 0))
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ i in l, ∃ W : Set (F.Slice (t i)), IsClosed W ∧ W.Nonempty ∧
      (μ.probability (t i) : Measure (F.Slice (t i))) Wᶜ ≤ ENNReal.ofReal η ∧
      ∀ y₁ ∈ W, ∀ y₂ ∈ W, F.kernelTransportGap (s i) (t i) (hst i) (y₁, y₂) ≤ η := by
  let ζ := min (η / 32) (1 / 2 : ℝ)
  have hζ : 0 < ζ := lt_min (by positivity) (by norm_num)
  have hζ1 : ζ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hζη : ζ ≤ η / 32 := min_le_left _ _
  obtain ⟨a, ha⟩ := hmass ζ hζ hζ1.le
  let f : ℝ → ℝ := fun d => (d + Real.sqrt ((H : ℝ) * d)) / (a : ℝ) ^ 2
  have hf : Continuous f := by
    exact (continuous_id.add (Real.continuous_sqrt.comp
      (continuous_const.mul continuous_id))).div_const _
  have hf0 : f 0 = 0 := by simp [f]
  have he : ∀ᶠ d in 𝓝 (0 : ℝ), f d < η / 2 :=
    hf.continuousAt.eventually_lt_const (by rw [hf0]; positivity)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp he
  let δ := r / 2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδsmall : f δ < η / 2 := hball (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hδ]
    exact half_lt_self hr)
  filter_upwards [hfin, ha, hgap.eventually (gt_mem_nhds hδ),
    hmean.eventually (gt_mem_nhds hδ)] with i hfini hai htimei hmeani
  obtain ⟨W, hWclosed, hWne, hWmass, hWgap⟩ :=
    μ.exists_closed_good_set_transportGap_scaled F hF (s i) (t i) (hst i)
      hfini
      hζ hζ1 a.property.1 hδ.le zero_lt_one hai
      (by simpa using htimei.le) (by simpa using hmeani.le)
  refine ⟨W, hWclosed, hWne, hWmass.trans (ENNReal.ofReal_le_ofReal (by linarith)), ?_⟩
  intro y₁ hy₁ y₂ hy₂
  have h := hWgap y₁ hy₁ y₂ hy₂
  simp only [mul_one] at h
  change _ ≤ f δ + 8 * ζ at h
  exact h.trans (by linarith)

/-- Along two coalescing time families, convergence of independent mean distances
produces closed good sets with arbitrarily small exceptional mass and transport gap. -/
theorem ConjugateHeatFlow.eventually_exists_closed_good_set_transportGap
    (F : MetricFlow.{u} I) {H : ℝ≥0} (hF : F.IsHConcentrated H)
    (μ : F.ConjugateHeatFlow) (t₀ : I)
    (hfin : ∀ T, metricVariance (μ.probability T : Measure (F.Slice T))
      (μ.probability T) ≠ ∞)
    {ι : Type v} (l : Filter ι) (s t : ι → I) (hst : ∀ i, s i ≤ t i)
    (hs : Tendsto (fun i => (s i : ℝ)) l (𝓝 (t₀ : ℝ)))
    (ht : Tendsto (fun i => (t i : ℝ)) l (𝓝 (t₀ : ℝ)))
    (hge : ∀ᶠ i in l, t₀ ≤ t i)
    (hmean : Tendsto (fun i =>
      (metricMeanDistance (μ.probability (t i) : Measure (F.Slice (t i)))
        (μ.probability (t i))).toReal -
      (metricMeanDistance (μ.probability (s i) : Measure (F.Slice (s i)))
        (μ.probability (s i))).toReal) l (𝓝 0))
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ i in l, ∃ W : Set (F.Slice (t i)), IsClosed W ∧ W.Nonempty ∧
      (μ.probability (t i) : Measure (F.Slice (t i))) Wᶜ ≤ ENNReal.ofReal η ∧
      ∀ y₁ ∈ W, ∀ y₂ ∈ W, F.kernelTransportGap (s i) (t i) (hst i) (y₁, y₂) ≤ η := by
  exact μ.eventually_exists_closed_good_set_transportGap_of_mass_bound F hF l s t hst
    (Eventually.of_forall fun i =>
      metricMeanDistance_ne_top_of_metricVariance_ne_top _ _ (hfin (t i)))
    (fun ζ hζ hζ1 => μ.eventually_massDistribution_pos_of_tendsto_from_future
      F hF t₀ hζ hζ1 hfin l t ht hge)
    (by simpa only [sub_self] using ht.sub hs) hmean hη

end Bamler.MetricFlow
