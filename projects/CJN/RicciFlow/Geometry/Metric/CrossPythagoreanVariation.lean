/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Geometry.Metric.PythagoreanVariation
import Mathlib.Analysis.Normed.Group.Basic
/-!
# Variation and decomposition of the two-time Pythagorean defect.
-/

noncomputable section
namespace RicciFlow.Geometry
private theorem abs_half_sq_distance_change_le
    {α : Type*} [PseudoMetricSpace α] (x y z : α) {B : ℝ}
    (hy : dist x y ≤ B) (hz : dist x z ≤ B) :
    |dist x y ^ 2 / 2 - dist x z ^ 2 / 2| ≤ B * dist y z := by
  have hdiff : |dist x y - dist x z| ≤ dist y z := by
    simpa only [dist_comm x] using abs_dist_sub_le y z x
  have heq : dist x y ^ 2 / 2 - dist x z ^ 2 / 2 =
      (dist x y - dist x z) * ((dist x y + dist x z) / 2) := by ring
  rw [heq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (dist x y + dist x z) / 2)]
  calc
    _ ≤ dist y z * ((dist x y + dist x z) / 2) :=
      mul_le_mul_of_nonneg_right hdiff (by positivity)
    _ ≤ dist y z * B := mul_le_mul_of_nonneg_left (by linarith) dist_nonneg
    _ = _ := mul_comm _ _
/-- Explicit second-endpoint variation of the actual mixed Pythagorean
cost, using only bounded distances and the original potential's Lipschitz bound. -/
theorem abs_pythagorean_defect_le_of_second_endpoint
    {α : Type*} [PseudoMetricSpace α] (F : α → α) (f : α → ℝ)
    (x y z : α) {B T L t : ℝ} (hT : 0 ≤ T)
    (hFy : dist (F x) y ≤ B) (hFz : dist (F x) z ≤ B)
    (hxy : dist x y ≤ B) (hxz : dist x z ≤ B)
    (hf : |f y - f z| ≤ L * dist y z) (ht : |t| ≤ T) :
    |dist (F x) y ^ 2 / 2 - dist x y ^ 2 / 2 - t * (f x - f y) - t ^ 2 / 2| ≤
      |dist (F x) z ^ 2 / 2 - dist x z ^ 2 / 2 - t * (f x - f z) - t ^ 2 / 2| +
        (2 * B + T * L) * dist y z := by
  let P := fun w => dist (F x) w ^ 2 / 2 - dist x w ^ 2 / 2 - t * (f x - f w) - t ^ 2 / 2
  have heq : P y - P z =
      (dist (F x) y ^ 2 / 2 - dist (F x) z ^ 2 / 2) -
        (dist x y ^ 2 / 2 - dist x z ^ 2 / 2) + t * (f y - f z) := by dsimp [P]; ring
  have hm : |t * (f y - f z)| ≤ T * (L * dist y z) := by
    rw [abs_mul]
    exact mul_le_mul ht hf (abs_nonneg _) hT
  have hb : |P y - P z| ≤ (2 * B + T * L) * dist y z := calc
    _ ≤ |dist (F x) y ^ 2 / 2 - dist (F x) z ^ 2 / 2| +
        |dist x y ^ 2 / 2 - dist x z ^ 2 / 2| + |t * (f y - f z)| := by
      rw [heq]
      exact (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    _ ≤ B * dist y z + B * dist y z + T * (L * dist y z) :=
      add_le_add (add_le_add (abs_half_sq_distance_change_le _ _ _ hFy hFz)
        (abs_half_sq_distance_change_le _ _ _ hxy hxz)) hm
    _ = _ := by ring
  have hh := abs_add_le (P y - P z) (P z)
  rw [sub_add_cancel] at hh
  exact hh.trans ((add_le_add hb le_rfl).trans_eq (add_comm _ _))

/-- The actual two-time Pythagorean defect splits into two one-time
mixed defects and the actual scalar coordinate-motion error. -/
theorem abs_cross_time_pythagorean_defect_le
    {α : Type*} [PseudoMetricSpace α] (F : ℝ → α → α) (f : α → ℝ)
    (t s : ℝ) (x y : α) :
    |dist (F t x) (F s y) ^ 2 / 2 - dist x y ^ 2 / 2 -
      (t - s) * (f x - f y) - (t - s) ^ 2 / 2| ≤
      |dist (F t x) (F s y) ^ 2 / 2 - dist x (F s y) ^ 2 / 2 -
        t * (f x - f (F s y)) - t ^ 2 / 2| +
      |dist (F s y) x ^ 2 / 2 - dist y x ^ 2 / 2 - s * (f y - f x) - s ^ 2 / 2| +
        |t| * |f (F s y) - f y - s| := by
  have heq : dist (F t x) (F s y) ^ 2 / 2 - dist x y ^ 2 / 2 -
      (t - s) * (f x - f y) - (t - s) ^ 2 / 2 =
      (dist (F t x) (F s y) ^ 2 / 2 - dist x (F s y) ^ 2 / 2 -
        t * (f x - f (F s y)) - t ^ 2 / 2) +
      (dist (F s y) x ^ 2 / 2 - dist y x ^ 2 / 2 - s * (f y - f x) - s ^ 2 / 2) -
        t * (f (F s y) - f y - s) := by rw [dist_comm (F s y) x, dist_comm y x]; ring
  rw [heq, ← abs_mul]
  exact (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
end RicciFlow.Geometry
