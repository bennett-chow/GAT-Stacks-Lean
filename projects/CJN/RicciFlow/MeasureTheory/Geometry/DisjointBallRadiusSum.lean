/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Radius-content upper bounds from actual disjoint Euclidean balls. -/

noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace EuclideanSpace

/-- Disjoint positive balls inside one Euclidean ball control the sum of
their unscaled radius powers. The canonical-volume cancellation is valid
also in rank zero and does not assume finite radius content in advance. -/
theorem radius_sum_le_of_disjoint_balls {k : ℕ} {ι : Type*} [Countable ι]
    (z : ι → EuclideanSpace ℝ (Fin k)) (ρ : ι → ℝ)
    (hρ : ∀ i, 0 < ρ i) {c R : ℝ} (hc : 0 < c) (hR : 0 < R)
    (w : EuclideanSpace ℝ (Fin k))
    (hdisjoint : Pairwise fun i j => Disjoint (Metric.ball (z i) (c * ρ i))
      (Metric.ball (z j) (c * ρ j)))
    (hsub : ∀ i, Metric.ball (z i) (c * ρ i) ⊆ Metric.ball w R) :
    (∑' i, ENNReal.ofReal (ρ i ^ k)) ≤ ENNReal.ofReal ((R / c) ^ k) := by
  let V := volume (Metric.ball (0 : EuclideanSpace ℝ (Fin k)) 1)
  have hV0 : V ≠ 0 :=
    (Metric.measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin k))
      (by norm_num : (0 : ℝ) < 1)).ne'
  have hVfin : V ≠ ⊤ := measure_ball_lt_top.ne
  have hball (i : ι) : volume (Metric.ball (z i) (c * ρ i)) =
      ENNReal.ofReal (c ^ k) * (ENNReal.ofReal (ρ i ^ k) * V) := by
    rw [Measure.addHaar_ball_of_pos volume (z i) (mul_pos hc (hρ i)),
      finrank_euclideanSpace, Fintype.card_fin, mul_pow,
      ENNReal.ofReal_mul (pow_nonneg hc.le k), mul_assoc]
  have hsum : (ENNReal.ofReal (c ^ k) * ∑' i, ENNReal.ofReal (ρ i ^ k)) * V ≤
      ENNReal.ofReal (R ^ k) * V := by
    calc
      _ = ∑' i, volume (Metric.ball (z i) (c * ρ i)) := by
        simp_rw [hball]
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, mul_assoc]
      _ = volume (⋃ i, Metric.ball (z i) (c * ρ i)) :=
        (measure_iUnion hdisjoint (fun _ => Metric.isOpen_ball.measurableSet)).symm
      _ ≤ volume (Metric.ball w R) := measure_mono (iUnion_subset hsub)
      _ = _ := by
        rw [Measure.addHaar_ball_of_pos volume w hR, finrank_euclideanSpace,
          Fintype.card_fin]
  have hs := (ENNReal.mul_le_mul_iff_left hV0 hVfin).mp hsum
  have hm := mul_le_mul' (le_rfl : ENNReal.ofReal (c ^ k)⁻¹ ≤
    ENNReal.ofReal (c ^ k)⁻¹) hs
  have hp : 0 < c ^ k := pow_pos hc k
  have he : (c ^ k)⁻¹ * R ^ k = (R / c) ^ k := by rw [div_pow, div_eq_mul_inv]; ring
  simpa only [← mul_assoc, ← ENNReal.ofReal_mul (inv_pos.mpr hp).le,
    inv_mul_cancel₀ hp.ne', ENNReal.ofReal_one, one_mul, he] using hm

end EuclideanSpace
