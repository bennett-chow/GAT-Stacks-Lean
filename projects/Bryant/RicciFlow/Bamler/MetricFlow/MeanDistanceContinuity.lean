/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.MeanDistanceGap
import RicciFlow.Topology.Order.CountableDiscontinuities
/-! # Mean-distance continuity from variance continuity
These estimates give the analytic implication in Theorem 4.9(f) to (b) for its chosen flow.
The universal transfer between conjugate heat flows is a separate obligation.
-/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
universe u
namespace Bamler.MetricFlow
variable {I : Set ℝ}

/-- The real backward mean estimate, with finiteness supplied by terminal variance. -/
theorem ConjugateHeatFlow.metricMeanDistance_toReal_le_add
    (F : MetricFlow.{u} I) {H : ℝ≥0} (hF : F.IsHConcentrated H)
    (μ ν : F.ConjugateHeatFlow) (s t : I) (hst : s ≤ t)
    (hfin : metricVariance (μ.probability t : Measure (F.Slice t)) (ν.probability t) ≠ ∞) :
    (metricMeanDistance (μ.probability s : Measure (F.Slice s)) (ν.probability s)).toReal ≤
      (metricMeanDistance (μ.probability t : Measure (F.Slice t)) (ν.probability t)).toReal +
      Real.sqrt ((H : ℝ) * ((t : ℝ) - s)) := by
  have hmt := metricMeanDistance_ne_top_of_metricVariance_ne_top _ _ hfin
  have h := ENNReal.toReal_mono (by finiteness)
    (μ.metricMeanDistance_le_add F hF ν s t hst)
  rw [ENNReal.toReal_add hmt (by finiteness), ← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal (mul_nonneg H.coe_nonneg (sub_nonneg.mpr hst)),
    ← Real.sqrt_eq_rpow] at h
  exact h
/-- A symmetric modulus bounds mean oscillation by variance oscillation and elapsed time. -/
theorem ConjugateHeatFlow.abs_metricMeanDistance_sub_le
    (F : MetricFlow.{u} I) {H : ℝ≥0} (hF : F.IsHConcentrated H)
    (μ ν : F.ConjugateHeatFlow) (s t : I)
    (hs : metricVariance (μ.probability s : Measure (F.Slice s)) (ν.probability s) ≠ ∞)
    (ht : metricVariance (μ.probability t : Measure (F.Slice t)) (ν.probability t) ≠ ∞) :
    |(metricMeanDistance (μ.probability t : Measure (F.Slice t)) (ν.probability t)).toReal -
      (metricMeanDistance (μ.probability s : Measure (F.Slice s)) (ν.probability s)).toReal| ≤
      Real.sqrt (|(metricVariance (μ.probability t : Measure (F.Slice t))
        (ν.probability t)).toReal -
        (metricVariance (μ.probability s : Measure (F.Slice s)) (ν.probability s)).toReal| +
        (H : ℝ) * |(t : ℝ) - s|) + 2 * Real.sqrt ((H : ℝ) * |(t : ℝ) - s|) := by
  have ordered : ∀ (s t : I), s ≤ t →
      metricVariance (μ.probability t : Measure (F.Slice t)) (ν.probability t) ≠ ∞ →
      |(metricMeanDistance (μ.probability t : Measure (F.Slice t)) (ν.probability t)).toReal -
        (metricMeanDistance (μ.probability s : Measure (F.Slice s)) (ν.probability s)).toReal| ≤
      Real.sqrt (|(metricVariance (μ.probability t : Measure (F.Slice t))
        (ν.probability t)).toReal -
        (metricVariance (μ.probability s : Measure (F.Slice s)) (ν.probability s)).toReal| +
        (H : ℝ) * ((t : ℝ) - s)) + 2 * Real.sqrt ((H : ℝ) * ((t : ℝ) - s)) := by
    intro s t hst hfin
    have hback := μ.metricMeanDistance_toReal_le_add F hF ν s t hst hfin
    have hforward := μ.metricMeanDistance_sub_le_sqrt_variance_gap F hF ν s t hst hfin
    have hroot := Real.sqrt_le_sqrt (add_le_add_right (le_abs_self
      ((metricVariance (μ.probability t : Measure (F.Slice t)) (ν.probability t)).toReal -
        (metricVariance (μ.probability s : Measure (F.Slice s)) (ν.probability s)).toReal))
      ((H : ℝ) * ((t : ℝ) - s)))
    simp only [add_comm ((H : ℝ) * ((t : ℝ) - s))] at hroot
    apply abs_le.mpr
    constructor
    · linarith [Real.sqrt_nonneg ((H : ℝ) * ((t : ℝ) - s)),
        Real.sqrt_nonneg (|(metricVariance (μ.probability t : Measure (F.Slice t))
          (ν.probability t)).toReal -
          (metricVariance (μ.probability s : Measure (F.Slice s)) (ν.probability s)).toReal| +
          (H : ℝ) * ((t : ℝ) - s))]
    · linarith
  rcases le_total s t with hst | hts
  · simpa only [abs_of_nonneg (show 0 ≤ (t : ℝ) - s from sub_nonneg.mpr hst)] using
      ordered s t hst ht
  · have h := ordered t s hts hs
    rw [abs_sub_comm
      (metricMeanDistance (μ.probability s : Measure (F.Slice s)) (ν.probability s)).toReal,
      abs_sub_comm
      (metricVariance (μ.probability s : Measure (F.Slice s)) (ν.probability s)).toReal] at h
    simpa only [abs_of_nonpos (show (t : ℝ) - s ≤ 0 from sub_nonpos.mpr hts), neg_sub] using h
/-- For a fixed finite-variance pair, variance continuity implies mean-distance continuity. -/
theorem ConjugateHeatFlow.continuousAt_metricMeanDistance_of_variance
    (F : MetricFlow.{u} I) {H : ℝ≥0} (hF : F.IsHConcentrated H)
    (μ ν : F.ConjugateHeatFlow)
    (hfin : ∀ t, metricVariance (μ.probability t : Measure (F.Slice t))
      (ν.probability t) ≠ ∞) (t₀ : I)
    (hv : ContinuousAt (fun t : I => (metricVariance
      (μ.probability t : Measure (F.Slice t)) (ν.probability t)).toReal) t₀) :
    ContinuousAt (fun t : I => (metricMeanDistance
      (μ.probability t : Measure (F.Slice t)) (ν.probability t)).toReal) t₀ := by
  let v (t : I) := (metricVariance (μ.probability t : Measure (F.Slice t))
    (ν.probability t)).toReal
  let m (t : I) := (metricMeanDistance (μ.probability t : Measure (F.Slice t))
    (ν.probability t)).toReal
  have hbound : ∀ t : I, ‖m t - m t₀‖ ≤
      Real.sqrt (|v t - v t₀| + (H : ℝ) * |(t : ℝ) - t₀|) +
      2 * Real.sqrt ((H : ℝ) * |(t : ℝ) - t₀|) := by
    intro t
    exact μ.abs_metricMeanDistance_sub_le F hF ν t₀ t (hfin t₀) (hfin t)
  have hc : ContinuousAt (fun t : I =>
      Real.sqrt (|v t - v t₀| + (H : ℝ) * |(t : ℝ) - t₀|) +
      2 * Real.sqrt ((H : ℝ) * |(t : ℝ) - t₀|)) t₀ :=
    ((hv.sub continuousAt_const).abs.add
      (continuousAt_const.mul (continuousAt_subtype_val.sub continuousAt_const).abs)).sqrt.add
      (continuousAt_const.mul
        (continuousAt_const.mul (continuousAt_subtype_val.sub continuousAt_const).abs).sqrt)
  have hz : Tendsto (fun t => m t - m t₀) (𝓝 t₀) (𝓝 0) :=
    squeeze_zero_norm hbound (by simpa only [sub_self, abs_zero, mul_zero, zero_add,
      Real.sqrt_zero, add_zero] using hc.tendsto)
  have h := hz.add_const (m t₀)
  change Tendsto m (𝓝 t₀) (𝓝 (m t₀))
  simpa only [sub_add_cancel, zero_add] using h
/-- A fixed finite-variance pair has only countably many variance discontinuities. -/
theorem ConjugateHeatFlow.countable_not_continuousAt_variance
    (F : MetricFlow.{u} I) {H : ℝ≥0} (hF : F.IsHConcentrated H)
    (μ ν : F.ConjugateHeatFlow)
    (hfin : ∀ t, metricVariance (μ.probability t : Measure (F.Slice t))
      (ν.probability t) ≠ ∞) :
    {t₀ | ¬ ContinuousAt (fun t : I => (metricVariance
      (μ.probability t : Measure (F.Slice t)) (ν.probability t)).toReal) t₀}.Countable := by
  have hmono := F.variance_add_time_monotone hF μ ν hfin
  apply hmono.countable_not_continuousAt_subtype_real.mono
  intro t₀ ht hcont
  apply ht
  have htime : ContinuousAt (fun t : I => (H : ℝ) * (t : ℝ)) t₀ :=
    continuousAt_const.mul continuousAt_subtype_val
  have h := hcont.sub htime
  change ContinuousAt (fun t : I =>
    ((metricVariance (μ.probability t : Measure (F.Slice t))
      (ν.probability t)).toReal + (H : ℝ) * (t : ℝ)) - (H : ℝ) * (t : ℝ)) t₀ at h
  simpa only [add_sub_cancel_right] using h
/-- A fixed finite-variance pair has only countably many mean-distance discontinuities.
The exceptional set may depend on the pair; this does not assert flow continuity. -/
theorem ConjugateHeatFlow.countable_not_continuousAt_metricMeanDistance
    (F : MetricFlow.{u} I) {H : ℝ≥0} (hF : F.IsHConcentrated H)
    (μ ν : F.ConjugateHeatFlow)
    (hfin : ∀ t, metricVariance (μ.probability t : Measure (F.Slice t))
      (ν.probability t) ≠ ∞) :
    {t₀ | ¬ ContinuousAt (fun t : I => (metricMeanDistance
      (μ.probability t : Measure (F.Slice t)) (ν.probability t)).toReal) t₀}.Countable := by
  apply (μ.countable_not_continuousAt_variance F hF ν hfin).mono
  intro t₀ ht hv
  exact ht (μ.continuousAt_metricMeanDistance_of_variance F hF ν hfin t₀ hv)

end Bamler.MetricFlow
