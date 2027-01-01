/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.MeanDistanceContinuity
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.MetricSpace.Cauchy
/-! # Finite scalar limits at times missing from a metric flow
Along decreasing times, concentration gives a variance limit. The symmetric
variance-to-mean modulus gives a mean-distance limit, without requiring a
reference slice at the limiting real time.
-/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
universe u
namespace Bamler.MetricFlow
/-- Finite cross variance has a nonnegative limit along decreasing times, even
when the limiting real time is outside the domain. -/
theorem ConjugateHeatFlow.exists_tendsto_variance_of_antitone
    {I : Set ℝ} (F : MetricFlow.{u} I) {H : ℝ≥0} (hF : F.IsHConcentrated H)
    (μ ν : F.ConjugateHeatFlow)
    (hfin : ∀ t, metricVariance (μ.probability t : Measure (F.Slice t))
      (ν.probability t) ≠ ∞)
    {s : ℕ → I} (hs : Antitone s) {a : ℝ}
    (ht : Tendsto (fun n => (s n : ℝ)) atTop (𝓝 a)) :
    ∃ V : ℝ, 0 ≤ V ∧ Tendsto (fun n =>
      (metricVariance (μ.probability (s n) : Measure (F.Slice (s n)))
        (ν.probability (s n))).toReal) atTop (𝓝 V) := by
  let v (t : I) := (metricVariance (μ.probability t : Measure (F.Slice t))
    (ν.probability t)).toReal
  let w (n : ℕ) := v (s n) + (H : ℝ) * (s n : ℝ)
  have ha : ∀ n, a ≤ (s n : ℝ) :=
    (show Antitone (fun n => (s n : ℝ)) from hs).le_of_tendsto ht
  have hw : Antitone w := (F.variance_add_time_monotone hF μ ν hfin).comp_antitone hs
  have hb : BddBelow (range w) := ⟨(H : ℝ) * a, by
    rintro _ ⟨n, rfl⟩
    exact (mul_le_mul_of_nonneg_left (ha n) H.coe_nonneg).trans
      (le_add_of_nonneg_left ENNReal.toReal_nonneg)⟩
  have hwlim := tendsto_atTop_ciInf hw hb
  have hvlim : Tendsto (fun n => v (s n)) atTop
      (𝓝 ((⨅ n, w n) - (H : ℝ) * a)) := by
    simpa only [w, add_sub_cancel_right] using
      hwlim.sub ((tendsto_const_nhds (x := (H : ℝ))).mul ht)
  exact ⟨_, le_of_tendsto_of_tendsto' tendsto_const_nhds hvlim
    (fun _ => ENNReal.toReal_nonneg), hvlim⟩

/-- Convergence of the times and finite cross variances makes the independent
mean distances Cauchy; monotonicity of the time sequence is not required. -/
theorem ConjugateHeatFlow.cauchySeq_mean_of_tendsto_variance
    {I : Set ℝ} (F : MetricFlow.{u} I) {H : ℝ≥0} (hF : F.IsHConcentrated H)
    (μ ν : F.ConjugateHeatFlow)
    {s : ℕ → I}
    (hfin : ∀ n, metricVariance (μ.probability (s n) : Measure (F.Slice (s n)))
      (ν.probability (s n)) ≠ ∞) {a V : ℝ}
    (ht : Tendsto (fun n => (s n : ℝ)) atTop (𝓝 a))
    (hv : Tendsto (fun n =>
      (metricVariance (μ.probability (s n) : Measure (F.Slice (s n)))
        (ν.probability (s n))).toReal) atTop (𝓝 V)) :
    CauchySeq (fun n =>
      (metricMeanDistance (μ.probability (s n) : Measure (F.Slice (s n)))
        (ν.probability (s n))).toReal) := by
  let v (n : ℕ) := (metricVariance (μ.probability (s n) : Measure (F.Slice (s n)))
    (ν.probability (s n))).toReal
  let m (n : ℕ) := (metricMeanDistance (μ.probability (s n) : Measure (F.Slice (s n)))
    (ν.probability (s n))).toReal
  have hf : Tendsto (Prod.fst : ℕ × ℕ → ℕ) atTop atTop := by
    rw [← prod_atTop_atTop_eq]
    exact tendsto_fst
  have hg : Tendsto (Prod.snd : ℕ × ℕ → ℕ) atTop atTop := by
    rw [← prod_atTop_atTop_eq]
    exact tendsto_snd
  have hdv : Tendsto (fun p : ℕ × ℕ => |v p.1 - v p.2|) atTop (𝓝 0) := by
    simpa only [Function.comp_def, v, sub_self, abs_zero] using ((hv.comp hf).sub (hv.comp hg)).abs
  have hdt : Tendsto (fun p : ℕ × ℕ => |(s p.1 : ℝ) - s p.2|) atTop (𝓝 0) := by
    simpa only [Function.comp_def, sub_self, abs_zero] using ((ht.comp hf).sub (ht.comp hg)).abs
  have hbound : ∀ p : ℕ × ℕ, dist (m p.1) (m p.2) ≤
      Real.sqrt (|v p.1 - v p.2| + (H : ℝ) * |(s p.1 : ℝ) - s p.2|) +
        2 * Real.sqrt ((H : ℝ) * |(s p.1 : ℝ) - s p.2|) := by
    intro p
    exact μ.abs_metricMeanDistance_sub_le F hF ν (s p.2) (s p.1) (hfin _) (hfin _)
  apply cauchySeq_iff_tendsto_dist_atTop_0.mpr
  exact squeeze_zero (fun _ => dist_nonneg) hbound (by
    simpa only [mul_zero, add_zero, Real.sqrt_zero] using
      (hdv.add ((tendsto_const_nhds (x := (H : ℝ))).mul hdt)).sqrt.add
        ((tendsto_const_nhds (x := (2 : ℝ))).mul
          ((tendsto_const_nhds (x := (H : ℝ))).mul hdt).sqrt))

/-- Both cross variance and independent mean distance have finite nonnegative
limits along any decreasing convergent sequence of times. -/
theorem ConjugateHeatFlow.exists_tendsto_variance_mean_of_antitone
    {I : Set ℝ} (F : MetricFlow.{u} I) {H : ℝ≥0} (hF : F.IsHConcentrated H)
    (μ ν : F.ConjugateHeatFlow)
    (hfin : ∀ t, metricVariance (μ.probability t : Measure (F.Slice t))
      (ν.probability t) ≠ ∞)
    {s : ℕ → I} (hs : Antitone s) {a : ℝ}
    (ht : Tendsto (fun n => (s n : ℝ)) atTop (𝓝 a)) :
    ∃ V M : ℝ, 0 ≤ V ∧ 0 ≤ M ∧
      Tendsto (fun n =>
        (metricVariance (μ.probability (s n) : Measure (F.Slice (s n)))
          (ν.probability (s n))).toReal) atTop (𝓝 V) ∧
      Tendsto (fun n =>
        (metricMeanDistance (μ.probability (s n) : Measure (F.Slice (s n)))
          (ν.probability (s n))).toReal) atTop (𝓝 M) := by
  obtain ⟨V, hV, hv⟩ := μ.exists_tendsto_variance_of_antitone F hF ν hfin hs ht
  obtain ⟨M, hm⟩ := cauchySeq_tendsto_of_complete
    (μ.cauchySeq_mean_of_tendsto_variance F hF ν (fun n => hfin (s n)) ht hv)
  exact ⟨V, M, hV, le_of_tendsto_of_tendsto' tendsto_const_nhds hm
    (fun _ => ENNReal.toReal_nonneg), hv, hm⟩

end Bamler.MetricFlow
