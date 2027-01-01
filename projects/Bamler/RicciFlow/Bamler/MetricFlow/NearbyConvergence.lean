/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.NearbyGoodSets
import RicciFlow.Bamler.MetricFlow.KernelAmbientSmallCost
import RicciFlow.Bamler.MetricFlow.BackwardCouplingCost
import RicciFlow.MeasureTheory.GromovWassersteinOne.AmbientCoupling
/-! # Actual ambient and changing-space convergence from a mean-distance gap
The common ambient is constructed from closed good sets and the canonical
backward coupling. This is a fixed-conjugate-flow input to Theorem 4.9(a,c).
-/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
  Bamler
open scoped ENNReal NNReal Topology
universe u v
namespace Bamler.MetricFlow
variable {I : Set ℝ}
/-- Uniform variance and one-scale mass bounds give an actual ambient with
small canonical cost, without assuming a slice at the limiting time. -/
theorem ConjugateHeatFlow.eventually_exists_ambient_small_cost_of_bounds
    (F : MetricFlow.{u} I) {H : ℝ≥0} (hF : F.IsHConcentrated H)
    (μ : F.ConjugateHeatFlow)
    {ι : Type v} (l : Filter ι) (s t : ι → I) (hst : ∀ i, s i ≤ t i)
    (hvar : ∃ V : ℝ≥0, ∀ᶠ i in l,
      metricVariance (μ.probability (t i) : Measure (F.Slice (t i)))
        (μ.probability (t i)) ≤ (V : ℝ≥0∞))
    (hmass : ∀ ζ : ℝ, 0 < ζ → ζ ≤ 1 → ∃ a : Ioo (0 : ℝ) 1, ∀ᶠ i in l,
      ENNReal.ofReal (a : ℝ) ≤ Compactness.massDistribution (μ.probability (t i)) 1 ζ)
    (htime : Tendsto (fun i => (t i : ℝ) - s i) l (𝓝 0))
    (hmean : Tendsto (fun i =>
      (metricMeanDistance (μ.probability (t i) : Measure (F.Slice (t i)))
        (μ.probability (t i))).toReal -
      (metricMeanDistance (μ.probability (s i) : Measure (F.Slice (s i)))
        (μ.probability (s i))).toReal) l (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∃ e : Metric.CommonEmbedding (F.Slice (s i)) (F.Slice (t i)),
      (∫⁻ p, edist (e.left p.1) (e.right p.2)
        ∂μ.backwardCoupling F (s i) (t i) (hst i)) < ENNReal.ofReal ε ∧
      e.cost (μ.probability (s i)) (μ.probability (t i)) ≤
        ∫⁻ p, edist (e.left p.1) (e.right p.2)
          ∂μ.backwardCoupling F (s i) (t i) (hst i) := by
  obtain ⟨V, hV⟩ := hvar
  obtain ⟨δ, hδ, _, hproduce⟩ := exists_kernel_ambient_with_small_cost H V hε
  have hgood := μ.eventually_exists_closed_good_set_transportGap_of_mass_bound
    F hF l s t hst (hV.mono fun i hi =>
      metricMeanDistance_ne_top_of_metricVariance_ne_top _ _
        (ne_top_of_le_ne_top ENNReal.coe_ne_top hi)) hmass htime hmean hδ
  filter_upwards [hV, hgood, htime.eventually (gt_mem_nhds hδ)] with i hVi hi htimei
  obtain ⟨W, _, hWne, hWmass, hWgap⟩ := hi
  obtain ⟨Z, mZ, f, g, hf, hg, _, hcost⟩ :=
    hproduce F (s i) (t i) (hst i) hWne hδ le_rfl hWgap
  let e := Metric.CommonEmbedding.ofIsometries hf hg
  have hsmall := hcost (μ.probability (t i)) hF htimei.le hVi
    ((measure_mono (compl_subset_compl.mpr (Metric.self_subset_thickening hδ W))).trans hWmass)
  have hm : Measurable (fun p : F.Slice (s i) × F.Slice (t i) =>
      edist (e.left p.1) (e.right p.2)) :=
    measurable_edist.comp
      ((e.isometry_left.continuous.measurable.comp measurable_fst).prodMk
        (e.isometry_right.continuous.measurable.comp measurable_snd))
  refine ⟨e, ?_, wassersteinOnePrimal_map_le_coupling_cost
    (μ.probability (s i)) (μ.probability (t i))
      (μ.backwardCoupling_isCoupling F (s i) (t i) (hst i))
      e.isometry_left e.isometry_right⟩
  rw [μ.lintegral_backwardCoupling F (s i) (t i) (hst i) _ hm]
  exact hsmall

/-- Explicit variance and mass bounds turn vanishing time and mean gaps
into changing-space transport convergence. -/
theorem ConjugateHeatFlow.tendsto_gromovWassersteinOne_of_bounds
    (F : MetricFlow.{u} I) {H : ℝ≥0} (hF : F.IsHConcentrated H)
    (μ : F.ConjugateHeatFlow)
    {ι : Type v} (l : Filter ι) (s t : ι → I) (hst : ∀ i, s i ≤ t i)
    (hvar : ∃ V : ℝ≥0, ∀ᶠ i in l,
      metricVariance (μ.probability (t i) : Measure (F.Slice (t i)))
        (μ.probability (t i)) ≤ (V : ℝ≥0∞))
    (hmass : ∀ ζ : ℝ, 0 < ζ → ζ ≤ 1 → ∃ a : Ioo (0 : ℝ) 1, ∀ᶠ i in l,
      ENNReal.ofReal (a : ℝ) ≤ Compactness.massDistribution (μ.probability (t i)) 1 ζ)
    (htime : Tendsto (fun i => (t i : ℝ) - s i) l (𝓝 0))
    (hmean : Tendsto (fun i =>
      (metricMeanDistance (μ.probability (t i) : Measure (F.Slice (t i)))
        (μ.probability (t i))).toReal -
      (metricMeanDistance (μ.probability (s i) : Measure (F.Slice (s i)))
        (μ.probability (s i))).toReal) l (𝓝 0)) :
    Tendsto (fun i => gromovWassersteinOne (μ.probability (s i)) (μ.probability (t i)))
      l (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨r, hr, hrε⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hε
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  filter_upwards [μ.eventually_exists_ambient_small_cost_of_bounds
    F hF l s t hst hvar hmass htime hmean hrR] with i hi
  obtain ⟨e, hcost, hmap⟩ := hi
  exact (gromovWassersteinOne_le_cost _ _ e).trans
    (hmap.trans ((hcost.trans (by simpa using hrε)).le))

/-- Small mean-distance gap produces an actual common ambient with small
canonical coupling cost along coalescing times. -/
theorem ConjugateHeatFlow.eventually_exists_ambient_small_cost_of_mean_gap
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
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∃ e : Metric.CommonEmbedding (F.Slice (s i)) (F.Slice (t i)),
      (∫⁻ p, edist (e.left p.1) (e.right p.2)
        ∂μ.backwardCoupling F (s i) (t i) (hst i)) < ENNReal.ofReal ε ∧
      e.cost (μ.probability (s i)) (μ.probability (t i)) ≤
        ∫⁻ p, edist (e.left p.1) (e.right p.2)
          ∂μ.backwardCoupling F (s i) (t i) (hst i) := by
  exact μ.eventually_exists_ambient_small_cost_of_bounds F hF l s t hst
    (μ.eventually_variance_le_of_tendsto_from_future F hF t₀ hfin l t ht hge)
    (fun ζ hζ hζ1 => μ.eventually_massDistribution_pos_of_tendsto_from_future
      F hF t₀ hζ hζ1 hfin l t ht hge)
    (by simpa only [sub_self] using ht.sub hs) hmean hε

/-- Mean-distance convergence gives changing-space W1 convergence along
coalescing times. The time domain need not be an interval. -/
theorem ConjugateHeatFlow.tendsto_gromovWassersteinOne_of_mean_gap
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
        (μ.probability (s i))).toReal) l (𝓝 0)) :
    Tendsto (fun i => gromovWassersteinOne (μ.probability (s i)) (μ.probability (t i)))
      l (𝓝 0) := by
  exact μ.tendsto_gromovWassersteinOne_of_bounds F hF l s t hst
    (μ.eventually_variance_le_of_tendsto_from_future F hF t₀ hfin l t ht hge)
    (fun ζ hζ hζ1 => μ.eventually_massDistribution_pos_of_tendsto_from_future
      F hF t₀ hζ hζ1 hfin l t ht hge)
    (by simpa only [sub_self] using ht.sub hs) hmean

end Bamler.MetricFlow
