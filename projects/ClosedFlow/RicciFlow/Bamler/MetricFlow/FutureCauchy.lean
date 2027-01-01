/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.FutureMomentLimits
import RicciFlow.Bamler.MetricFlow.NearbyConvergence
import RicciFlow.MeasureTheory.GromovWassersteinOne.Completeness
import RicciFlow.MeasureTheory.GromovWassersteinOne.CauchyRealization
import RicciFlow.MeasureTheory.MetricVariance.IsometricLimit
/-! # Metric-measure limits at new right-limit times
This is the single-conjugate-flow first step of journal Theorem 4.16.
The limiting ambient and measure here may depend on that flow. A universal
limiting slice and an extension of all kernels are separate obligations.
-/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
universe u
namespace Bamler.MetricFlow
/-- Slices carrying one finite-variance conjugate probability flow become
arbitrarily close in GW1 along decreasing times approaching a missing time. -/
theorem ConjugateHeatFlow.tendsto_gromovWassersteinOne_pair_of_antitone
    {I : Set ℝ} (F : MetricFlow.{u} I) {H : ℝ≥0} (hF : F.IsHConcentrated H)
    (μ : F.ConjugateHeatFlow)
    (hfin : ∀ t, metricVariance (μ.probability t : Measure (F.Slice t))
      (μ.probability t) ≠ ∞)
    {s : ℕ → I} (hs : Antitone s) {a : ℝ} (haI : a ∉ I)
    (ht : Tendsto (fun n => (s n : ℝ)) atTop (𝓝 a)) :
    Tendsto (fun p : ℕ × ℕ =>
      gromovWassersteinOne (μ.probability (s p.1)) (μ.probability (s p.2)))
      atTop (𝓝 0) := by
  obtain ⟨V, M, _, _, hv, hm⟩ :=
    μ.exists_tendsto_variance_mean_of_antitone F hF μ hfin hs ht
  have hmin : Tendsto (fun p : ℕ × ℕ => min p.1 p.2) atTop atTop := by
    apply tendsto_atTop.mpr
    intro N
    exact eventually_atTop.mpr ⟨(N, N), fun p hp => le_min hp.1 hp.2⟩
  have hmax : Tendsto (fun p : ℕ × ℕ => max p.1 p.2) atTop atTop :=
    tendsto_atTop_mono (fun p => min_le_max) hmin
  have ha : ∀ n, a < (s n : ℝ) := by
    intro n
    have hn := (show Antitone (fun n => (s n : ℝ)) from hs).le_of_tendsto ht n
    exact lt_of_le_of_ne hn (fun he => haI (he ▸ (s n).property))
  have hacc : ∀ δ : ℝ, 0 < δ → ∃ T : I, a < T ∧ (T : ℝ) < a + δ := by
    intro δ hδ
    obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds (by linarith : a < a + δ))).exists
    exact ⟨s n, ha n, hn⟩
  let lo (p : ℕ × ℕ) := s (max p.1 p.2)
  let hi (p : ℕ × ℕ) := s (min p.1 p.2)
  have horder (p : ℕ × ℕ) : lo p ≤ hi p := hs min_le_max
  have hvar : ∃ B : ℝ≥0, ∀ᶠ p : ℕ × ℕ in atTop,
      metricVariance (μ.probability (hi p) : Measure (F.Slice (hi p)))
        (μ.probability (hi p)) ≤ (B : ℝ≥0∞) := by
    let B : ℝ≥0 := ⟨|V| + 1, by positivity⟩
    refine ⟨B, ?_⟩
    have hb : V < (B : ℝ) := by change V < |V| + 1; linarith [le_abs_self V]
    filter_upwards [hmin.eventually (hv.eventually (gt_mem_nhds hb))] with p hp
    exact (ENNReal.toReal_le_toReal (hfin _) ENNReal.coe_ne_top).mp (by
      simpa only [ENNReal.coe_toReal] using hp.le)
  have hmass : ∀ ζ : ℝ, 0 < ζ → ζ ≤ 1 → ∃ b : Ioo (0 : ℝ) 1,
      ∀ᶠ p : ℕ × ℕ in atTop, ENNReal.ofReal (b : ℝ) ≤
        Compactness.massDistribution (μ.probability (hi p)) 1 ζ := by
    intro ζ hζ hζ1
    exact μ.eventually_massDistribution_pos_of_right_accumulation
      F hF hζ hζ1 hacc hfin atTop hi (ht.comp hmin)
  have htime : Tendsto (fun p : ℕ × ℕ => (hi p : ℝ) - lo p) atTop (𝓝 0) := by
    simpa only [Function.comp_def, sub_self] using (ht.comp hmin).sub (ht.comp hmax)
  have hmean : Tendsto (fun p : ℕ × ℕ =>
      (metricMeanDistance (μ.probability (hi p) : Measure (F.Slice (hi p)))
        (μ.probability (hi p))).toReal -
      (metricMeanDistance (μ.probability (lo p) : Measure (F.Slice (lo p)))
        (μ.probability (lo p))).toReal) atTop (𝓝 0) := by
    simpa only [Function.comp_def, sub_self] using (hm.comp hmin).sub (hm.comp hmax)
  have hgw := μ.tendsto_gromovWassersteinOne_of_bounds
    F hF atTop lo hi horder hvar hmass htime hmean
  apply hgw.congr
  intro p
  rcases le_total p.1 p.2 with hp | hp
  · exact (congrArg₂ (fun i j : ℕ =>
      gromovWassersteinOne (μ.probability (s i)) (μ.probability (s j)))
        (max_eq_right hp) (min_eq_left hp)).trans (gromovWassersteinOne_comm _ _)
  · exact congrArg₂ (fun i j : ℕ =>
      gromovWassersteinOne (μ.probability (s i)) (μ.probability (s j)))
        (max_eq_left hp) (min_eq_right hp)

/-- Bundled metric-probability slices form a Cauchy sequence at a new right-limit time. -/
theorem ConjugateHeatFlow.cauchySeq_metricProbabilitySpace_of_antitone
    {I : Set ℝ} (F : MetricFlow.{u} I) {H : ℝ≥0} (hF : F.IsHConcentrated H)
    (μ : F.ConjugateHeatFlow)
    (hfin : ∀ t, metricVariance (μ.probability t : Measure (F.Slice t))
      (μ.probability t) ≠ ∞)
    {s : ℕ → I} (hs : Antitone s) {a : ℝ} (haI : a ∉ I)
    (ht : Tendsto (fun n => (s n : ℝ)) atTop (𝓝 a)) :
    CauchySeq (fun n => MetricProbabilitySpace.ofProbabilityMeasure (μ.probability (s n))) := by
  have hgw := μ.tendsto_gromovWassersteinOne_pair_of_antitone F hF hfin hs haI ht
  apply EMetric.cauchySeq_iff.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hgw.eventually (gt_mem_nhds hε))
  refine ⟨max N.1 N.2, fun m hm n hn => ?_⟩
  exact hN (m, n) ⟨(le_max_left _ _).trans hm, (le_max_right _ _).trans hn⟩

/-- One actual complete separable metric-probability limit realizes a subsequence
by isometric embeddings with primal transport convergence, and is a GW1 limit
of the entire sequence. The ambient may depend on the chosen conjugate flow. -/
theorem ConjugateHeatFlow.exists_realized_future_limit
    {I : Set ℝ} (F : MetricFlow.{u} I) {H : ℝ≥0} (hF : F.IsHConcentrated H)
    (μ : F.ConjugateHeatFlow)
    (hfin : ∀ t, metricVariance (μ.probability t : Measure (F.Slice t))
      (μ.probability t) ≠ ∞)
    {s : ℕ → I} (hs : Antitone s) {a : ℝ} (haI : a ∉ I)
    (ht : Tendsto (fun n => (s n : ℝ)) atTop (𝓝 a)) :
    ∃ L : MetricProbabilitySpace.{u},
      Tendsto (fun n => gromovWassersteinOne (μ.probability (s n)) L.probability)
        atTop (𝓝 0) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ i : ∀ n, F.Slice (s (φ n)) → L.Space,
        (∀ n, Isometry (i n)) ∧
        Tendsto (fun n => wassersteinOnePrimal ((μ.probability (s (φ n))).map (i n))
          L.probability) atTop (𝓝 0) := by
  let S : ℕ → MetricProbabilitySpace.{u} :=
    fun n => MetricProbabilitySpace.ofProbabilityMeasure (μ.probability (s n))
  have hS : CauchySeq S := μ.cauchySeq_metricProbabilitySpace_of_antitone F hF hfin hs haI ht
  obtain ⟨φ, hφ, L, i, hi, hlim⟩ :=
    MetricProbabilitySpace.exists_subsequence_realization_of_cauchy S hS
  have hsub : Tendsto (S ∘ φ) atTop (𝓝 L) := by
    apply tendsto_iff_edist_tendsto_0.mpr
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ => bot_le) (fun n => by
        change gromovWassersteinOne (S (φ n)).probability L.probability ≤ _
        simpa only [ProbabilityMeasure.map_id] using
          gromovWassersteinOne_le_of_isometries (S (φ n)).probability L.probability
            (hi n) (isometry_id (α := L.Space)))
  refine ⟨L, ?_, φ, hφ, i, hi, hlim⟩
  exact tendsto_iff_edist_tendsto_0.mp
    (tendsto_nhds_of_cauchySeq_of_subseq hS hφ.tendsto_atTop hsub)

/-- The realized limit has finite variance bounded by the exact scalar variance
limit. No probability at the missing time is assumed in this construction. -/
theorem ConjugateHeatFlow.exists_finiteVariance_realized_future_limit
    {I : Set ℝ} (F : MetricFlow.{u} I) {H : ℝ≥0} (hF : F.IsHConcentrated H)
    (μ : F.ConjugateHeatFlow)
    (hfin : ∀ t, metricVariance (μ.probability t : Measure (F.Slice t))
      (μ.probability t) ≠ ∞)
    {s : ℕ → I} (hs : Antitone s) {a : ℝ} (haI : a ∉ I)
    (ht : Tendsto (fun n => (s n : ℝ)) atTop (𝓝 a)) :
    ∃ (V : ℝ) (L : MetricProbabilitySpace.{u}), 0 ≤ V ∧
      Tendsto (fun n => (metricVariance
        (μ.probability (s n) : Measure (F.Slice (s n))) (μ.probability (s n))).toReal)
        atTop (𝓝 V) ∧
      metricVariance (L.probability : Measure L.Space) L.probability ≤ ENNReal.ofReal V ∧
      Tendsto (fun n => gromovWassersteinOne (μ.probability (s n)) L.probability)
        atTop (𝓝 0) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ i : ∀ n, F.Slice (s (φ n)) → L.Space,
        (∀ n, Isometry (i n)) ∧
        Tendsto (fun n => wassersteinOnePrimal ((μ.probability (s (φ n))).map (i n))
          L.probability) atTop (𝓝 0) := by
  obtain ⟨V, hV, hv⟩ := μ.exists_tendsto_variance_of_antitone F hF μ hfin hs ht
  obtain ⟨L, hL, φ, hφ, i, hi, hlim⟩ := μ.exists_realized_future_limit F hF hfin hs haI ht
  refine ⟨V, L, hV, hv, ?_, hL, φ, hφ, i, hi, hlim⟩
  apply metricVariance_le_of_tendsto_map_isometry
    (fun n => μ.probability (s (φ n))) L.probability i hi
    (tendsto_of_wassersteinOnePrimal_tendsto_zero hlim)
  have he : ∀ n, ENNReal.ofReal
      (metricVariance (μ.probability (s (φ n)) : Measure (F.Slice (s (φ n))))
        (μ.probability (s (φ n)))).toReal =
      metricVariance (μ.probability (s (φ n)) : Measure (F.Slice (s (φ n))))
        (μ.probability (s (φ n))) := fun n => ENNReal.ofReal_toReal (hfin _)
  simpa only [Function.comp_def, he] using ENNReal.tendsto_ofReal (hv.comp hφ.tendsto_atTop)

end Bamler.MetricFlow
