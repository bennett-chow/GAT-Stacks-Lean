/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Compactness.Precompactness
import RicciFlow.Bamler.Compactness.Stability
import RicciFlow.MeasureTheory.GromovWassersteinOne.CauchyRealization

/-!
# Compactness of Bamler's controlled metric-measure class
-/

open MeasureTheory ProbabilityMeasure Set Function TopologicalSpace Filter Metric
open scoped ENNReal Topology

universe u v

namespace Bamler.Compactness
/-- Bamler's controlled class is closed in Gromov–Wasserstein distance. This is the
closed-ball formulation of journal Lemma 2.18. -/
theorem isClosed_metricMeasureClass (r : ℝ) (V : NNReal) (b : ℝ → ℝ) :
    IsClosed (metricMeasureClass.{u} r V b) := by
  classical
  apply IsSeqClosed.isClosed
  intro ps p hps hp
  choose s hsfull hsb hseq using hps
  have hsc : CauchySeq s := by
    rw [EMetric.cauchySeq_iff] at *
    have hc := EMetric.cauchySeq_iff.mp hp.cauchySeq
    intro ε hε
    obtain ⟨N, hN⟩ := hc ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    have h := hN m hm n hn
    rw [← hseq m, ← hseq n, MetricMeasureSpace.edist_ofProbabilityMeasure] at h
    exact h
  obtain ⟨φ, hφ, L, i, hi, hlim⟩ :=
    MetricProbabilitySpace.exists_subsequence_realization_of_cauchy s hsc
  have hLb : HasVarianceMassBounds L.probability r V b := by
    apply hasVarianceMassBounds_of_tendsto (tendsto_of_wassersteinOnePrimal_tendsto_zero hlim)
    exact Eventually.of_forall (fun n => (hasVarianceMassBounds_map_isometry
      (s (φ n)).probability (hi n) r V b).mpr (hsb (φ n)))
  have hsub : Tendsto (ps ∘ φ) atTop
      (𝓝 (MetricMeasureSpace.ofProbabilityMeasure L.probability)) := by
    apply tendsto_iff_edist_tendsto_0.mpr
    have hbound (n : ℕ) :
        edist (ps (φ n)) (MetricMeasureSpace.ofProbabilityMeasure L.probability) ≤
          wassersteinOnePrimal ((s (φ n)).probability.map (i n)) L.probability := by
      rw [← hseq, MetricMeasureSpace.edist_ofProbabilityMeasure]
      simpa only [ProbabilityMeasure.map_id] using
        gromovWassersteinOne_le_of_isometries (s (φ n)).probability L.probability
          (hi n) (isometry_id (α := L.Space))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ => bot_le) hbound
  have hpL : p = MetricMeasureSpace.ofProbabilityMeasure L.probability :=
    tendsto_nhds_unique (hp.comp hφ.tendsto_atTop) hsub
  let S := MetricProbabilitySpace.ofProbabilityMeasure L.probability.onSupport
  refine ⟨S, (show (L.probability.onSupport :
      Measure (L.probability : Measure L.Space).support).IsOpenPosMeasure from inferInstance),
    (hasVarianceMassBounds_onSupport L.probability r V b).mpr hLb, ?_⟩
  rw [hpL]
  apply edist_eq_zero.mp
  rw [MetricMeasureSpace.edist_ofProbabilityMeasure]
  exact gromovWassersteinOne_eq_zero_of_isometry_map_eq _ _
    isometry_subtype_coe (onSupport_map_subtype L.probability)
/-- Bamler's variance-and-mass-controlled class is compact. This is journal Theorem
2.20 in the direct closed-ball formulation, including the zero-variance case. -/
theorem isCompact_metricMeasureClass {r : ℝ} (hr : 0 < r) (V : NNReal) (b : ℝ → ℝ)
    (hb : ∀ δ ∈ Ioc (0 : ℝ) 1, 0 < b δ) :
    IsCompact (metricMeasureClass.{u} r V b) :=
  isCompact_iff_totallyBounded_isComplete.mpr
    ⟨totallyBounded_metricMeasureClass r hr V b hb, (isClosed_metricMeasureClass r V b).isComplete⟩
end Bamler.Compactness
