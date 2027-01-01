/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Calculus.SmoothPositivePart

/-!
# A smooth upper maximum for positive partition normalization

The normalized cutoff sum must never exceed one. A merely nonnegative smooth
interpolation of a constant and the identity does not guarantee that property.
This construction majorizes both, and agrees with the identity past a fixed
transition interval. It reuses the integral of the smooth transition.
-/
open MeasureTheory Set
open scoped ContDiff
noncomputable section
namespace Real

/-- Past its transition interval, the smoothed positive part is affine. -/
theorem smoothPositivePart_eq_affine {ε t : ℝ} (hε : 0 < ε) (ht : ε ≤ t) :
    smoothPositivePart ε t = smoothPositivePart ε ε + t - ε := by
  have hc : Continuous (fun s : ℝ => smoothTransition (s / ε)) :=
    smoothTransition.continuous.comp (continuous_id.div_const ε)
  have htail : (∫ s in ε..t, smoothTransition (s / ε)) = t - ε := by
    calc
      _ = ∫ s in ε..t, (1 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro s hs
        apply smoothTransition.one_of_one_le
        apply (le_div_iff₀ hε).mpr
        simpa only [one_mul, min_eq_left ht] using hs.1
      _ = _ := by simp
  have h := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hc.intervalIntegrable 0 ε) (hc.intervalIntegrable ε t)
  change smoothPositivePart ε ε + _ = smoothPositivePart ε t at h
  rw [htail] at h
  linarith

/-- A smooth majorant of `max a t`, constant below `a - ε` and equal to `t`
above `a + ε`, for positive smoothing scale. -/
def smoothMaxConst (ε a t : ℝ) : ℝ :=
  a + smoothPositivePart ε (t - a + (ε - smoothPositivePart ε ε))

theorem contDiff_smoothMaxConst (ε a : ℝ) : ContDiff ℝ ∞ (smoothMaxConst ε a) :=
  contDiff_const.add ((contDiff_smoothPositivePart ε).comp
    ((contDiff_id.sub contDiff_const).add contDiff_const))

theorem le_smoothMaxConst_left {ε a t : ℝ} (hε : 0 < ε) :
    a ≤ smoothMaxConst ε a t := by
  unfold smoothMaxConst
  exact le_add_of_nonneg_right (smoothPositivePart_nonneg hε)

theorem le_smoothMaxConst_right {ε a t : ℝ} (hε : 0 < ε) :
    t ≤ smoothMaxConst ε a t := by
  let s := t - a + (ε - smoothPositivePart ε ε)
  rcases le_total ε s with hs | hs
  · rw [smoothMaxConst, smoothPositivePart_eq_affine hε hs]
    dsimp [s]
    linarith
  · have h := (lipschitzWith_smoothPositivePart ε).norm_sub_le ε s
    simp only [NNReal.coe_one, one_mul, Real.norm_eq_abs] at h
    rw [abs_of_nonneg (sub_nonneg.mpr hs)] at h
    have hl := (le_abs_self (smoothPositivePart ε ε - smoothPositivePart ε s)).trans h
    change t ≤ a + smoothPositivePart ε s
    dsimp [s] at hl ⊢
    linarith

theorem smoothMaxConst_eq_left {ε a t : ℝ} (hε : 0 < ε) (ht : t ≤ a - ε) :
    smoothMaxConst ε a t = a := by
  rw [smoothMaxConst, smoothPositivePart_of_nonpos hε, add_zero]
  linarith [smoothPositivePart_nonneg (t := ε) hε]

theorem smoothMaxConst_eq_right {ε a t : ℝ} (hε : 0 < ε) (ht : a + ε ≤ t) :
    smoothMaxConst ε a t = t := by
  have hb : smoothPositivePart ε ε ≤ ε := by
    simpa only [max_eq_left hε.le] using smoothPositivePart_le_max (t := ε) hε
  rw [smoothMaxConst, smoothPositivePart_eq_affine hε (by linarith)]
  ring

/-- A positive smooth normalizer dominates its input, so division preserves
nonnegativity and gives a subpartition rather than an overweighted family. -/
theorem smoothMaxConst_pos {ε a t : ℝ} (hε : 0 < ε) (ha : 0 < a) :
    0 < smoothMaxConst ε a t := ha.trans_le (le_smoothMaxConst_left hε)

end Real
