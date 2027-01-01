/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Real

/-! A real-line packing bound for uniformly relatively separated balls. -/
noncomputable section
open Set MeasureTheory Metric Function
open scoped BigOperators ENNReal

/-- Inflated pairwise-disjoint intervals cannot pack more total length than
their containing interval. This bounds the original union and tests the
strength of proposed relative-separation covering statements. -/
theorem Real.volume_union_balls_le_of_center_separation
    {ι : Type*} [Finite ι] (z r : ι → ℝ) {R rmax q : ℝ}
    (hR : 0 ≤ R) (hrmax : 0 ≤ rmax) (hq : 1 ≤ q)
    (hz : ∀ j, |z j| ≤ R) (hr : ∀ j, 0 ≤ r j) (hmax : ∀ j, r j ≤ rmax)
    (hsep : ∀ j k, j ≠ k → q * (r j + r k) ≤ dist (z j) (z k)) :
    volume.real (⋃ j, ball (z j) (r j)) ≤ 2 * (R + q * rmax) / q := by
  let : Fintype ι := Fintype.ofFinite ι
  have hq0 : 0 < q := by linarith
  have hdis : Pairwise (Disjoint on fun j => ball (z j) (q * r j)) := by
    intro j k hjk
    apply disjoint_left.mpr
    intro x hx hy
    have hh := dist_triangle (z j) x (z k)
    have hx' : dist (z j) x < q * r j := by simpa only [Metric.mem_ball, dist_comm] using hx
    have hy' : dist x (z k) < q * r k := hy
    nlinarith [hsep j k hjk]
  have hsub : (⋃ j, ball (z j) (q * r j)) ⊆ ball (0 : ℝ) (R + q * rmax) := by
    intro x hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp hx
    have hzj : dist (z j) 0 ≤ R := by simpa only [Real.dist_eq, sub_zero] using hz j
    have hj' : dist x (z j) < q * r j := hj
    have hqj := mul_le_mul_of_nonneg_left (hmax j) hq0.le
    change dist x 0 < R + q * rmax
    linarith [dist_triangle x (z j) 0]
  have hfin (j : ι) : volume (ball (z j) (q * r j)) ≠ ∞ := by
    rw [Real.volume_ball]
    exact ENNReal.ofReal_ne_top
  have hm := measureReal_mono (μ := volume) hsub
    (by rw [Real.volume_ball]; exact ENNReal.ofReal_ne_top)
  rw [measureReal_iUnion_fintype hdis (fun _ => isOpen_ball.measurableSet) hfin] at hm
  have hvol (x s : ℝ) (hs : 0 ≤ s) : volume.real (ball x s) = 2 * s := by
    rw [measureReal_def, Real.volume_ball, ENNReal.toReal_ofReal (mul_nonneg (by norm_num) hs)]
  simp_rw [hvol _ _ (mul_nonneg hq0.le (hr _))] at hm
  rw [hvol _ _ (add_nonneg hR (mul_nonneg hq0.le hrmax))] at hm
  have hsum : ∑ j, 2 * (q * r j) = q * ∑ j, 2 * r j := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hsum] at hm
  have hupper := measureReal_iUnion_fintype_le (μ := volume) (fun j => ball (z j) (r j))
  simp_rw [hvol _ _ (hr _)] at hupper
  exact hupper.trans ((le_div_iff₀ hq0).mpr (by nlinarith [hm]))
