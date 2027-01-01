/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.NearbyConvergence
import RicciFlow.Bamler.MetricFlow.TimeContinuity
import RicciFlow.MeasureTheory.GromovWassersteinOne.MeanDistance
import Mathlib.Topology.Order.Lattice
/-! # Time continuity and changing-space convergence
Journal Theorem 4.9(a,c) is proved with every time-subset and conjugate-flow
quantifier retained. The proof needs neither a support nor a nonemptiness
assumption, since both assertions are universal rather than existential.
-/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
  Bamler
open scoped ENNReal NNReal Topology
universe u v
namespace Bamler.MetricFlow
variable {I : Set ℝ}
/-- For a fixed finite-variance conjugate heat flow, continuity of its independent
mean distance implies convergence of its metric-measure slices in GW1. -/
theorem ConjugateHeatFlow.tendsto_gromovWassersteinOne_of_continuousAt_mean
    (F : MetricFlow.{u} I) {H : ℝ≥0} (hF : F.IsHConcentrated H)
    (μ : F.ConjugateHeatFlow) (t₀ : I)
    (hfin : ∀ t, metricVariance (μ.probability t : Measure (F.Slice t))
      (μ.probability t) ≠ ∞)
    (hc : ContinuousAt (fun t => (metricMeanDistance
      (μ.probability t : Measure (F.Slice t)) (μ.probability t)).toReal) t₀) :
    Tendsto (fun t => gromovWassersteinOne (μ.probability t) (μ.probability t₀))
      (𝓝 t₀) (𝓝 0) := by
  let s : I → I := fun t => min t t₀
  let t : I → I := fun t => max t t₀
  have hs : Tendsto s (𝓝 t₀) (𝓝 t₀) := by
    convert (tendsto_id (α := I) (x := 𝓝 t₀)).min
      (tendsto_const_nhds (x := t₀)) using 1 <;> simp [s]
  have ht : Tendsto t (𝓝 t₀) (𝓝 t₀) := by
    convert (tendsto_id (α := I) (x := 𝓝 t₀)).max
      (tendsto_const_nhds (x := t₀)) using 1 <;> simp [t]
  have hmean := (hc.tendsto.comp ht).sub (hc.tendsto.comp hs)
  simp only [sub_self] at hmean
  have h := μ.tendsto_gromovWassersteinOne_of_mean_gap F hF t₀ hfin (𝓝 t₀) s t
    (fun i => min_le_max) (continuous_subtype_val.tendsto t₀ |>.comp hs)
    (continuous_subtype_val.tendsto t₀ |>.comp ht)
    (Eventually.of_forall fun _ => le_max_right _ _) hmean
  apply h.congr'
  apply Eventually.of_forall
  intro i
  change gromovWassersteinOne (μ.probability (min i t₀)) (μ.probability (max i t₀)) =
    gromovWassersteinOne (μ.probability i) (μ.probability t₀)
  rcases le_total i t₀ with hi | hi
  · rw [min_eq_left hi, max_eq_right hi]
  · rw [min_eq_right hi, max_eq_left hi]
    exact gromovWassersteinOne_comm _ _

/-- For a fixed finite-variance conjugate heat flow, mean continuity and GW1
slice convergence are equivalent. Full support is unnecessary. -/
theorem ConjugateHeatFlow.continuousAt_mean_iff_tendsto_gromovWassersteinOne
    (F : MetricFlow.{u} I) {H : ℝ≥0} (hF : F.IsHConcentrated H)
    (μ : F.ConjugateHeatFlow) (t₀ : I)
    (hfin : ∀ t, metricVariance (μ.probability t : Measure (F.Slice t))
      (μ.probability t) ≠ ∞) :
    ContinuousAt (fun t => (metricMeanDistance
      (μ.probability t : Measure (F.Slice t)) (μ.probability t)).toReal) t₀ ↔
    Tendsto (fun t => gromovWassersteinOne (μ.probability t) (μ.probability t₀))
      (𝓝 t₀) (𝓝 0) := by
  refine ⟨μ.tendsto_gromovWassersteinOne_of_continuousAt_mean F hF t₀ hfin, ?_⟩
  intro h
  let m : I → ℝ := fun t =>
    (metricMeanDistance (μ.probability t : Measure (F.Slice t)) (μ.probability t)).toReal
  have hbound : ∀ t, ENNReal.ofReal |m t - m t₀| ≤
      2 * gromovWassersteinOne (μ.probability t) (μ.probability t₀) :=
    fun t => abs_sub_metricMeanDistance_toReal_le_gromovWassersteinOne _ _
      (metricMeanDistance_ne_top_of_metricVariance_ne_top _ _ (hfin t))
      (metricMeanDistance_ne_top_of_metricVariance_ne_top _ _ (hfin t₀))
  have hupper : Tendsto (fun t => 2 * gromovWassersteinOne
      (μ.probability t) (μ.probability t₀)) (𝓝 t₀) (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      (ENNReal.continuous_const_mul
        (by norm_num : (2 : ℝ≥0∞) ≠ ∞)).tendsto 0 |>.comp h
  have hdist := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
    (fun _ => bot_le) hbound
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hreal := (ENNReal.tendsto_toReal_zero_iff (fun _ => ENNReal.ofReal_ne_top)).mpr hdist
  simpa only [ENNReal.toReal_ofReal (abs_nonneg _), Real.dist_eq, m] using hreal

/-- Journal Theorem 4.9(a,c): universal time continuity is equivalent to GW1
convergence for every finite-variance conjugate heat flow on every time subset.
This universal equivalence does not require intrinsic full support or nonempty slices. -/
theorem isTimeContinuousAt_iff_tendsto_gromovWassersteinOne
    (F : MetricFlow.{u} I) {H : ℝ≥0} (hF : F.IsHConcentrated H) (t₀ : I) :
    F.IsTimeContinuousAt t₀ ↔
    ∀ (J : Set ℝ) (hJI : J ⊆ I) (h₀ : (t₀ : ℝ) ∈ J)
      (μ : (F.restrict hJI).ConjugateHeatFlow),
      (∀ t, metricVariance
        (μ.probability t : Measure ((F.restrict hJI).Slice t)) (μ.probability t) ≠ ∞) →
      Tendsto (fun t => gromovWassersteinOne (μ.probability t) (μ.probability ⟨t₀, h₀⟩))
        (𝓝 ⟨t₀, h₀⟩) (𝓝 0) := by
  constructor
  · intro hc J hJI h₀ μ hfin
    exact (μ.continuousAt_mean_iff_tendsto_gromovWassersteinOne
      (F.restrict hJI) (hF.restrict F hJI) ⟨t₀, h₀⟩ hfin).mp (hc J hJI h₀ μ hfin)
  · intro hc J hJI h₀ μ hfin
    exact (μ.continuousAt_mean_iff_tendsto_gromovWassersteinOne
      (F.restrict hJI) (hF.restrict F hJI) ⟨t₀, h₀⟩ hfin).mpr (hc J hJI h₀ μ hfin)
end Bamler.MetricFlow
