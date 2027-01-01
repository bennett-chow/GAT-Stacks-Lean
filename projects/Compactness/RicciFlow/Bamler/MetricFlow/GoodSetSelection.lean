/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Filter.ApproximateSelectionFilter
import RicciFlow.Bamler.MetricFlow.NearbyGoodSets
/-! # Selecting one family of nearby-slice good sets
The chosen errors tend to zero; the sets are closed and nonempty and have
vanishing exceptional reference mass and kernel transport distortion.
-/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
  Bamler
open scoped ENNReal NNReal Topology
universe u v
namespace Bamler.MetricFlow
variable {I : Set ℝ}
/-- Eventual mass bounds and vanishing time and mean gaps select a single
family of closed good sets, with positive errors tending to zero. No limiting
slice is needed. The given auxiliary error enables selection on a general filter. -/
theorem ConjugateHeatFlow.exists_good_sets_tendsto_zero_of_mass_bound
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
      ∃ W : ∀ i, Set (F.Slice (t i)), ∀ i, IsClosed (W i) ∧ (W i).Nonempty ∧
        (ν.probability (t i) : Measure (F.Slice (t i))) (W i)ᶜ ≤ ENNReal.ofReal (δ i) ∧
        ∀ x ∈ W i, ∀ y ∈ W i, F.kernelTransportGap (s i) (t i) (hst i) (x, y) ≤ δ i := by
  let Y : ι → Type := fun i => {d : ℝ // 0 < d ∧
    ∃ W : Set (F.Slice (t i)), IsClosed W ∧ W.Nonempty ∧
      (ν.probability (t i) : Measure (F.Slice (t i))) Wᶜ ≤ ENNReal.ofReal d ∧
      ∀ x ∈ W, ∀ y ∈ W, F.kernelTransportGap (s i) (t i) (hst i) (x, y) ≤ d}
  let c : ∀ i, Y i → ℝ≥0∞ := fun _ d => ENNReal.ofReal d.val
  have hfinite : ∀ i, ∃ d : Y i, c i d ≠ ∞ := by
    intro i
    obtain ⟨x⟩ := (ν.probability (t i)).nonempty
    have hgood : ∃ W : Set (F.Slice (t i)), IsClosed W ∧ W.Nonempty ∧
        (ν.probability (t i) : Measure (F.Slice (t i))) Wᶜ ≤ ENNReal.ofReal 1 ∧
        ∀ y ∈ W, ∀ z ∈ W, F.kernelTransportGap (s i) (t i) (hst i) (y, z) ≤ 1 := by
      refine ⟨{x}, isClosed_singleton, singleton_nonempty _, ?_, ?_⟩
      · simpa only [ENNReal.ofReal_one] using
          (prob_le_one : (ν.probability (t i) : Measure (F.Slice (t i))) {x}ᶜ ≤ 1)
      · intro y hy z hz
        have hyx : y = x := mem_singleton_iff.mp hy
        have hzx : z = x := mem_singleton_iff.mp hz
        subst y
        subst z
        exact (F.kernelTransportGap_le_dist (s i) (t i) (hst i) (x, x)).trans
          (by simp)
    exact ⟨⟨1, zero_lt_one, hgood⟩, ENNReal.ofReal_ne_top⟩
  have hsmall : ∀ r : ℝ, 0 < r → ∀ᶠ i in l, ∃ d : Y i, c i d < ENNReal.ofReal r := by
    intro r hr
    filter_upwards [ν.eventually_exists_closed_good_set_transportGap_of_mass_bound
      F hF l s t hst hfin hmass hgap hmean (half_pos hr)] with i hi
    refine ⟨⟨r / 2, half_pos hr, hi⟩, ?_⟩
    exact (ENNReal.ofReal_lt_ofReal_iff hr).mpr (half_lt_self hr)
  obtain ⟨d, hd⟩ := ENNReal.exists_tendsto_zero_of_eventually_exists_of_error
    l c hfinite e he he0 hsmall
  choose W hW using (fun i => (d i).property.2)
  refine ⟨fun i => (d i).val, fun i => (d i).property.1, ?_, W, hW⟩
  have hreal := (ENNReal.tendsto_toReal_zero_iff (fun i => ENNReal.ofReal_ne_top)).mpr hd
  simpa only [c, ENNReal.toReal_ofReal (le_of_lt (d _).property.1)] using hreal

/-- Select one family of closed good sets and positive errors tending to zero.
The positive auxiliary error permits selection on an arbitrary parameter filter. -/
theorem ConjugateHeatFlow.exists_good_sets_tendsto_zero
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
      ∃ W : ∀ i, Set (F.Slice (t i)), ∀ i, IsClosed (W i) ∧ (W i).Nonempty ∧
        (ν.probability (t i) : Measure (F.Slice (t i))) (W i)ᶜ ≤ ENNReal.ofReal (δ i) ∧
        ∀ x ∈ W i, ∀ y ∈ W i, F.kernelTransportGap (s i) (t i) (hst i) (x, y) ≤ δ i := by
  exact ν.exists_good_sets_tendsto_zero_of_mass_bound F hF l s t hst
    (Eventually.of_forall fun i =>
      metricMeanDistance_ne_top_of_metricVariance_ne_top _ _ (hfin (t i)))
    (fun ζ hζ hζ1 => ν.eventually_massDistribution_pos_of_tendsto_from_future
      F hF t₀ hζ hζ1 hfin l t ht hge)
    (by simpa only [sub_self] using ht.sub hs) hmean e he he0

end Bamler.MetricFlow
