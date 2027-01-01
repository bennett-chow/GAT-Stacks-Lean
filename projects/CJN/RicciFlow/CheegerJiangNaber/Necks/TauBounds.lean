/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Necks.Geometry
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Explicit bounds for the fixed dimensional neck factor from the Euclidean coordinate cube. -/

noncomputable section
open Set MeasureTheory WithLp
open scoped ENNReal NNReal
namespace CheegerJiangNaber
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison

/-- The canonical Euclidean unit ball lies in the coordinate cube. -/
theorem euclideanUnitBallVolume_le_two_pow {n : ℕ} (hn : 0 < n) :
    euclideanUnitBallVolume n ≤ (2 : ℝ) ^ n := by
  let S : Set (Fin n → ℝ) := (toLp 2) ⁻¹' Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1
  have hS : S ⊆ Set.pi Set.univ (fun _ : Fin n => Set.Icc (-1 : ℝ) 1) := by
    intro x hx i _
    have hnorm : ‖toLp 2 x‖ < 1 := by
      simpa only [S, mem_preimage, Metric.mem_ball, dist_zero_right] using hx
    have hi : |x i| < 1 := (PiLp.norm_apply_le (toLp 2 x) i).trans_lt hnorm
    exact ⟨(abs_lt.mp hi).1.le, (abs_lt.mp hi).2.le⟩
  have hbox : volume (Set.pi Set.univ (fun _ : Fin n => Set.Icc (-1 : ℝ) 1)) =
      ENNReal.ofReal ((2 : ℝ) ^ n) := by
    rw [volume_pi_pi]
    simp only [Real.volume_Icc]
    norm_num [ENNReal.ofReal_pow]
  have hvol : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) ≤
      ENNReal.ofReal ((2 : ℝ) ^ n) := by
    rw [← (PiLp.volume_preserving_toLp (Fin n)).measure_preimage
      measurableSet_ball.nullMeasurableSet]
    exact (measure_mono hS).trans_eq hbox
  have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol
  rw [euclidean_volume_unitBall n hn, ENNReal.toReal_ofReal (by positivity)] at hh
  exact hh

/-- The source's fixed dimensional neck factor decays at least geometrically. -/
theorem neckTau_le_exponential {n : ℕ} (hn : 0 < n) :
    (neckTau n : ℝ) ≤ (2 / (10 : ℝ) ^ 10) ^ n := by
  change ((10 : ℝ) ^ (10 * n))⁻¹ * euclideanUnitBallVolume n ≤ _
  calc
    _ ≤ ((10 : ℝ) ^ (10 * n))⁻¹ * (2 : ℝ) ^ n :=
      mul_le_mul_of_nonneg_left (euclideanUnitBallVolume_le_two_pow hn) (by positivity)
    _ = _ := by rw [pow_mul, div_pow, div_eq_mul_inv]; ring

/-- The actual fixed neck factor absorbs a linear dimension loss. -/
theorem dimension_mul_neckTau_lt {n : ℕ} (hn : 0 < n) :
    (n : ℝ) * neckTau n < 1 / 1000 := by
  have hn2 : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast n.lt_two_pow_self.le
  calc
    _ ≤ (2 : ℝ) ^ n * (neckTau n : ℝ) := mul_le_mul_of_nonneg_right hn2 (by positivity)
    _ ≤ (2 : ℝ) ^ n * (2 / (10 : ℝ) ^ 10) ^ n :=
      mul_le_mul_of_nonneg_left (neckTau_le_exponential hn) (by positivity)
    _ = (4 / (10 : ℝ) ^ 10) ^ n := by rw [← mul_pow]; congr 1; ring
    _ ≤ 4 / (10 : ℝ) ^ 10 := by
      simpa only [pow_one] using pow_le_pow_of_le_one
        (by norm_num : 0 ≤ 4 / (10 : ℝ) ^ 10) (by norm_num) hn
    _ < 1 / 1000 := by norm_num

/-- In positive dimension the actual neck factor is uniformly small. -/
theorem neckTau_lt_one_div_thousand {n : ℕ} (hn : 0 < n) :
    (neckTau n : ℝ) < 1 / 1000 := by
  have hτ : 0 < (neckTau n : ℝ) := by exact_mod_cast neckTau_pos n
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hsmall := dimension_mul_neckTau_lt hn
  nlinarith [mul_le_mul_of_nonneg_right hnR hτ.le]

end CheegerJiangNaber
