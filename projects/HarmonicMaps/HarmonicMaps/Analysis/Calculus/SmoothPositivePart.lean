/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Smooth approximation of the positive part

Integrating the standard smooth transition gives a one-sided smooth approximation
to `max t 0`, with error at most the positive smoothing scale and derivative in
`[0,1]`. The explicit approximation supplies regularized radial test functions.
-/

open MeasureTheory Set
open scoped ContDiff
noncomputable section
namespace Real

/-- A smooth one-sided approximation to the positive part, at smoothing scale `ε`. -/
def smoothPositivePart (ε t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, smoothTransition (s / ε)

theorem hasDerivAt_smoothPositivePart (ε t : ℝ) :
    HasDerivAt (smoothPositivePart ε) (smoothTransition (t / ε)) t := by
  have hc : Continuous (fun s : ℝ => smoothTransition (s / ε)) :=
    smoothTransition.continuous.comp (continuous_id.div_const ε)
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

theorem deriv_smoothPositivePart (ε t : ℝ) :
    deriv (smoothPositivePart ε) t = smoothTransition (t / ε) :=
  (hasDerivAt_smoothPositivePart ε t).deriv

theorem contDiff_smoothPositivePart (ε : ℝ) : ContDiff ℝ ∞ (smoothPositivePart ε) := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun t => (hasDerivAt_smoothPositivePart ε t).differentiableAt, ?_⟩
  simp only [funext (deriv_smoothPositivePart ε)]
  exact smoothTransition.contDiff.comp (contDiff_id.div_const ε)

theorem smoothPositivePart_of_nonpos {ε t : ℝ} (hε : 0 < ε) (ht : t ≤ 0) :
    smoothPositivePart ε t = 0 := by
  unfold smoothPositivePart
  rw [intervalIntegral.integral_symm]
  have hzero : (∫ s in t..0, smoothTransition (s / ε)) = 0 := by
    calc
      _ = ∫ s in t..0, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro s hs
        exact smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
          (by simpa only [max_eq_right ht] using hs.2) hε.le)
      _ = 0 := by simp
  rw [hzero, neg_zero]

theorem smoothPositivePart_nonneg {ε t : ℝ} (hε : 0 < ε) :
    0 ≤ smoothPositivePart ε t := by
  rcases le_total t 0 with ht | ht
  · rw [smoothPositivePart_of_nonpos hε ht]
  · exact intervalIntegral.integral_nonneg_of_forall ht (fun s => smoothTransition.nonneg (s / ε))

theorem smoothPositivePart_le_max {ε t : ℝ} (hε : 0 < ε) :
    smoothPositivePart ε t ≤ max t 0 := by
  rcases le_total t 0 with ht | ht
  · rw [smoothPositivePart_of_nonpos hε ht, max_eq_right ht]
  · rw [max_eq_left ht]
    calc
      _ ≤ ∫ s in (0 : ℝ)..t, (1 : ℝ) := by
        apply intervalIntegral.integral_mono_on ht
          ((smoothTransition.continuous.comp (continuous_id.div_const ε)).intervalIntegrable _ _)
          (continuous_const.intervalIntegrable _ _)
        intro s _
        exact smoothTransition.le_one _
      _ = t := by simp


theorem max_sub_le_smoothPositivePart {ε t : ℝ} (hε : 0 < ε) :
    max t 0 - ε ≤ smoothPositivePart ε t := by
  rcases le_total t 0 with ht | ht
  · rw [smoothPositivePart_of_nonpos hε ht, max_eq_right ht]
    linarith
  rw [max_eq_left ht]
  rcases le_total t ε with htε | hεt
  · exact (sub_nonpos.mpr htε).trans (smoothPositivePart_nonneg hε)
  have hc : Continuous (fun s : ℝ => smoothTransition (s / ε)) :=
    smoothTransition.continuous.comp (continuous_id.div_const ε)
  have htail : (∫ s in ε..t, smoothTransition (s / ε)) = t - ε := by
    calc
      _ = ∫ s in ε..t, (1 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro s hs
        apply smoothTransition.one_of_one_le
        apply (le_div_iff₀ hε).mpr
        simpa only [one_mul, min_eq_left hεt] using hs.1
      _ = t - ε := by simp
  have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hc.intervalIntegrable 0 ε) (hc.intervalIntegrable ε t)
  change smoothPositivePart ε ε + _ = smoothPositivePart ε t at hadd
  rw [htail] at hadd
  have hn := smoothPositivePart_nonneg (t := ε) hε
  linarith

theorem abs_smoothPositivePart_sub_max_le {ε t : ℝ} (hε : 0 < ε) :
    |smoothPositivePart ε t - max t 0| ≤ ε := by
  rw [abs_of_nonpos (sub_nonpos.mpr (smoothPositivePart_le_max hε))]
  linarith [max_sub_le_smoothPositivePart (t := t) hε]

theorem lipschitzWith_smoothPositivePart (ε : ℝ) : LipschitzWith 1 (smoothPositivePart ε) := by
  apply lipschitzWith_of_nnnorm_deriv_le
    (fun t => (hasDerivAt_smoothPositivePart ε t).differentiableAt)
  intro t
  change ‖deriv (smoothPositivePart ε) t‖ ≤ (1 : ℝ)
  rw [deriv_smoothPositivePart, Real.norm_of_nonneg (smoothTransition.nonneg _)]
  exact smoothTransition.le_one _

end Real
