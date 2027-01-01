/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.MeasureTheory.RealSeparatedPacking

/-! An uncovered-mass obstruction to fixed relative-gap almost-covers. -/
noncomputable section
open Set MeasureTheory Metric
open scoped ENNReal

/-- Uniform relative center separation on the real line leaves an explicit
amount of mass uncovered. In particular, radius-at-most-one balls centered
in B10 with factor3/2 center separation leave at least14/3 uncovered. -/
theorem Real.volume_uncovered_ball_ge_of_center_separation
    {ι : Type*} [Finite ι] (z r : ι → ℝ) {R rmax q : ℝ}
    (hR : 0 ≤ R) (hrmax : 0 ≤ rmax) (hq : 1 ≤ q)
    (hz : ∀ j, |z j| ≤ R) (hr : ∀ j, 0 ≤ r j) (hmax : ∀ j, r j ≤ rmax)
    (hsep : ∀ j k, j ≠ k → q * (r j + r k) ≤ dist (z j) (z k)) :
    2 * R - 2 * (R + q * rmax) / q ≤
      volume.real (ball (0 : ℝ) R \ ⋃ j, ball (z j) (r j)) := by
  let : Fintype ι := Fintype.ofFinite ι
  have hh := Real.volume_union_balls_le_of_center_separation
    z r hR hrmax hq hz hr hmax hsep
  have hm : MeasurableSet (⋃ j, ball (z j) (r j)) :=
    MeasurableSet.iUnion fun _ => isOpen_ball.measurableSet
  have hfin : volume (⋃ j, ball (z j) (r j)) ≠ ∞ := by
    apply ne_of_lt
    apply lt_of_le_of_lt (measure_iUnion_fintype_le volume _)
    exact ENNReal.sum_lt_top.mpr fun j _ => by
      rw [Real.volume_ball]
      exact ENNReal.ofReal_lt_top
  have hpart := measureReal_sdiff_add_inter (μ := volume) (s := ball (0 : ℝ) R) hm
    (by rw [Real.volume_ball]; exact ENNReal.ofReal_ne_top)
  have hle := measureReal_mono (μ := volume)
    (s₁ := ball (0 : ℝ) R ∩ ⋃ j, ball (z j) (r j)) inter_subset_right hfin
  have hball : volume.real (ball (0 : ℝ) R) = 2 * R := by
    rw [measureReal_def, Real.volume_ball,
      ENNReal.toReal_ofReal (mul_nonneg (by norm_num) hR)]
  rw [hball] at hpart
  linarith
