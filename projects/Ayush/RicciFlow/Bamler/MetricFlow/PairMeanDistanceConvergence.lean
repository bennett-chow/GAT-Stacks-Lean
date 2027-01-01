/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.PairIntrinsicSliceBound
import RicciFlow.Bamler.MetricFlow.ConjugateMeanDistance
import RicciFlow.MeasureTheory.GromovWassersteinOne.MeanDistance
/-! # Actual mean-distance convergence from intrinsic flow convergence -/
open Set Filter MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal Topology
namespace Bamler.MetricFlowPair
universe u
/-- Intrinsic convergence retaining a common actual time implies convergence
of the distinguished real mean distances there, whenever the relevant first
moments are finite. No variance or concentration bound is required. -/
theorem tendsto_meanDistance_of_tendsto_fDistance
    {A J : Set ℝ} (P : ℕ → MetricFlowPair.{u} A) (Q : MetricFlowPair.{u} A)
    (h : Tendsto (fun n => fDistance (P n) Q J) atTop (𝓝 0))
    (t : Q.times) (ht : (t : ℝ) ∈ J) (htP : ∀ n, (t : ℝ) ∈ (P n).times)
    (hP : ∀ n, metricMeanDistance
      ((P n).conjugate.probability ⟨t, htP n⟩ : Measure ((P n).flow.Slice ⟨t, htP n⟩))
      ((P n).conjugate.probability ⟨t, htP n⟩) ≠ ∞)
    (hQ : metricMeanDistance (Q.conjugate.probability t : Measure (Q.flow.Slice t))
      (Q.conjugate.probability t) ≠ ∞) :
    Tendsto (fun n => (P n).conjugate.meanDistance ⟨t, htP n⟩) atTop
      (𝓝 (Q.conjugate.meanDistance t)) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (h.eventually_lt_const (ENNReal.ofReal_pos.mpr (half_pos hε)))
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq]
  apply (ENNReal.ofReal_lt_ofReal_iff hε).mp
  calc
    _ ≤ 2 * gromovWassersteinOne ((P n).conjugate.probability ⟨t, htP n⟩)
        (Q.conjugate.probability t) :=
      abs_sub_metricMeanDistance_toReal_le_gromovWassersteinOne _ _ (hP n) hQ
    _ ≤ 2 * fDistance (P n) Q J := by
      gcongr
      exact gromovWassersteinOne_le_fDistance (P n) Q J ⟨t, htP n, t.2⟩ ht
    _ < 2 * ENNReal.ofReal (ε / 2) := by
      simpa only [mul_comm] using ENNReal.mul_lt_mul_left
        (by norm_num : (2 : ENNReal) ≠ 0) (by norm_num : (2 : ENNReal) ≠ ∞) (hN n hn)
    _ = ENNReal.ofReal ε := by
      rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1
      ring
end Bamler.MetricFlowPair
