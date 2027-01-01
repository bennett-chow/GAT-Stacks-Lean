/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import Mathlib.Analysis.Calculus.BumpFunction.Convolution

/-! # Smooth approximation with a prescribed bound on the shift -/

open MeasureTheory Metric Set Function
open scoped ContDiff Convolution

namespace Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {K : Set E} {F : E → ℝ} {r δ : ℝ}

/-- One radius controls the oscillation around all points of a
compact set and can be chosen below any prescribed scale. -/
theorem exists_small_oscillation_radius (hk : IsCompact K) (hf : Continuous F)
    (hr : 0 < r) (hd : 0 < δ) :
    ∃ s : ℝ, 0 < s ∧ s ≤ r ∧ ∀ x ∈ K, ∀ y ∈ ball x s, dist (F y) (F x) ≤ δ := by
  have hc : IsCompact (cthickening r K) := hk.cthickening
  obtain ⟨t, ht, small⟩ := Metric.uniformContinuousOn_iff.mp
    (hc.uniformContinuousOn_of_continuous hf.continuousOn) δ hd
  refine ⟨min t r, lt_min ht hr, min_le_right _ _, fun x hx y hy => ?_⟩
  have near : closedBall x r ⊆ cthickening r K :=
    (closedBall_subset_cthickening_singleton x r).trans
      (cthickening_subset_of_subset r (singleton_subset_iff.mpr hx))
  obtain ⟨hyt, hyr⟩ := lt_min_iff.mp (mem_ball.mp hy)
  exact (small y (near (mem_closedBall.mpr hyr.le)) x
    (near (mem_closedBall_self hr.le)) hyt).le

/-- The same smooth average is used in the uniform estimate and the
mean inequalities. Only nonzero weights require a bound on the shift. -/
theorem exists_small_mean_kernel [MeasurableSpace E] [BorelSpace E]
    (ν : Measure E) [ν.IsAddHaarMeasure] (hk : IsCompact K) (hf : Continuous F)
    (hr : 0 < r) (hd : 0 < δ) :
    ∃ w : E → ℝ, Continuous w ∧ HasCompactSupport w ∧ (∀ t, 0 ≤ w t) ∧
      support w ⊆ ball 0 r ∧ ContDiff ℝ ∞ (fun x => ∫ t, w t * F (x - t) ∂ν) ∧
      ∀ x ∈ K, |(∫ t, w t * F (x - t) ∂ν) - F x| ≤ δ := by
  obtain ⟨s, hs, bound, small⟩ := exists_small_oscillation_radius hk hf hr hd
  let k : ContDiffBump (0 : E) := ⟨s / 2, s, half_pos hs, half_lt_self hs⟩
  have kw : HasCompactSupport (k.normed ν) := k.hasCompactSupport_normed
  have hw : ContDiff ℝ ∞ (k.normed ν) := k.contDiff_normed
  refine ⟨k.normed ν, hw.continuous, kw, fun _ => k.nonneg_normed _, ?_, ?_, ?_⟩
  · rw [k.support_normed_eq]
    exact ball_subset_ball bound
  · exact kw.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) hw hf.locallyIntegrable
  · intro x hx
    have value : dist ((k.normed ν ⋆[ContinuousLinearMap.lsmul ℝ ℝ, ν] F) x) (F x) ≤ δ :=
      k.dist_normed_convolution_le hf.aestronglyMeasurable (small x hx)
    rw [Real.dist_eq] at value
    exact value

end Real
