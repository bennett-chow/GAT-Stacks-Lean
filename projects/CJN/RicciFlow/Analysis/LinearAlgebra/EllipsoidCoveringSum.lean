/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.LinearAlgebra.InverseEllipsoids

/-! Radius-content lower bounds from actual countable inverse-ellipsoid coverings. -/

noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace Matrix

/-- A countable inverse-ellipsoid covering and a common positive determinant
lower bound force a lower bound on the sum of radius powers. This includes
rank zero and does not require finite total radius content. -/
theorem radius_sum_lower_of_inverseEllipsoid_cover {k : ℕ} {ι : Type*} [Countable ι]
    (A : ι → Matrix (Fin k) (Fin k) ℝ) (z : ι → EuclideanSpace ℝ (Fin k))
    (ρ : ι → ℝ) (hρ : ∀ i, 0 < ρ i) {c r : ℝ} (hc : 0 < c) (hr : 0 < r)
    (hdet : ∀ i, c ≤ (A i).det) (w : EuclideanSpace ℝ (Fin k))
    (hcover : Metric.ball w r ⊆ ⋃ i, (A i).inverseEllipsoid (z i) (ρ i)) :
    ENNReal.ofReal (c * r ^ k) ≤ ∑' i, ENNReal.ofReal (ρ i ^ k) := by
  let V := volume (Metric.ball (0 : EuclideanSpace ℝ (Fin k)) 1)
  have hV0 : V ≠ 0 :=
    (Metric.measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin k))
      (by norm_num : (0 : ℝ) < 1)).ne'
  have hVfin : V ≠ ⊤ := measure_ball_lt_top.ne
  have hball : volume (Metric.ball w r) = ENNReal.ofReal (r ^ k) * V := by
    rw [Measure.addHaar_ball_of_pos volume w hr, finrank_euclideanSpace, Fintype.card_fin]
  have heach (i : ι) : volume ((A i).inverseEllipsoid (z i) (ρ i)) ≤
      ENNReal.ofReal c⁻¹ * (ENNReal.ofReal (ρ i ^ k) * V) := by
    have hi := volume_inverseEllipsoid_le_of_det_lower (A i) hc (hdet i) (z i) (ρ i)
    simpa only [Measure.addHaar_ball_of_pos volume
      (0 : EuclideanSpace ℝ (Fin k)) (hρ i), finrank_euclideanSpace,
      Fintype.card_fin, V] using hi
  have hvol : ENNReal.ofReal (r ^ k) * V ≤
      (ENNReal.ofReal c⁻¹ * ∑' i, ENNReal.ofReal (ρ i ^ k)) * V := by
    calc
      _ = volume (Metric.ball w r) := hball.symm
      _ ≤ volume (⋃ i, (A i).inverseEllipsoid (z i) (ρ i)) := measure_mono hcover
      _ ≤ ∑' i, volume ((A i).inverseEllipsoid (z i) (ρ i)) := measure_iUnion_le _
      _ ≤ ∑' i, ENNReal.ofReal c⁻¹ * (ENNReal.ofReal (ρ i ^ k) * V) :=
        ENNReal.tsum_le_tsum heach
      _ = _ := by rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, mul_assoc]
  have hs := (ENNReal.mul_le_mul_iff_left hV0 hVfin).mp hvol
  have hm := mul_le_mul' (le_rfl : ENNReal.ofReal c ≤ ENNReal.ofReal c) hs
  simpa only [← mul_assoc, ← ENNReal.ofReal_mul hc.le,
    mul_inv_cancel₀ hc.ne', ENNReal.ofReal_one, one_mul] using hm

end Matrix
