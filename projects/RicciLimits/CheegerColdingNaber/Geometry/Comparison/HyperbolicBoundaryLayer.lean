/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.Comparison.ModelCurvatureLimit
import Mathlib.Tactic

/-! Explicit linear decay of the unit hyperbolic model boundary layer. -/
noncomputable section
open Set MeasureTheory
namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison

/-- The normalized radial model mass of a width `1-a` boundary layer decays
linearly, with an explicit dimension-only constant and curvature parameter one. -/
theorem hyperbolic_unit_boundary_layer_le (d : ℕ) {a : ℝ}
    (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    1 - hyperbolicRadialVolume 1 d a / hyperbolicRadialVolume 1 d 1 ≤
      ((d : ℝ) + 1) * Real.exp d * (1 - a) := by
  have hpos : 0 < hyperbolicRadialVolume 1 d 1 :=
    hyperbolicRadialVolume_pos (by norm_num) (by norm_num)
  have hlow : 1 ≤ ((d : ℝ) + 1) * hyperbolicRadialVolume 1 d 1 := by
    have h := (hyperbolicRadialVolume_euclidean_bounds d (by norm_num : (0 : ℝ) ≤ 1)
      (by norm_num : (0 : ℝ) ≤ 1)).1
    rw [hyperbolicRadialVolume_zero, one_pow] at h
    exact (div_le_iff₀ (by positivity : 0 < (d : ℝ) + 1)).mp h
      |>.trans_eq (by ring)
  have hgap : hyperbolicRadialVolume 1 d 1 - hyperbolicRadialVolume 1 d a ≤
      Real.exp d * (1 - a) := by
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      ((hyperbolicDen_continuous 1 d).intervalIntegrable (μ := volume) 0 a)
      ((hyperbolicDen_continuous 1 d).intervalIntegrable (μ := volume) a 1)
    have heq : hyperbolicRadialVolume 1 d 1 - hyperbolicRadialVolume 1 d a =
        ∫ t in a..1, hyperbolicDensity 1 d t := by
      dsimp only [hyperbolicRadialVolume]
      linarith only [hsplit]
    rw [heq]
    have hi := intervalIntegral.integral_mono_on ha1
      ((hyperbolicDen_continuous 1 d).intervalIntegrable (μ := volume) a 1)
      (continuous_const.intervalIntegrable (μ := volume) a 1)
      (g := fun _ : ℝ => Real.exp d) (by
        intro t ht
        have ht0 := ha.trans ht.1
        have hp : t ^ d ≤ 1 := pow_le_one₀ ht0 ht.2
        have he : Real.exp (1 * (d : ℝ) * t) ≤ Real.exp d := by
          apply Real.exp_le_exp.mpr
          simpa only [one_mul, mul_one] using
            mul_le_mul_of_nonneg_left ht.2 (Nat.cast_nonneg d : (0 : ℝ) ≤ d)
        exact (hyperbolicDen_le d (by norm_num : (0 : ℝ) ≤ 1) ht0).trans
          ((mul_le_mul hp he (Real.exp_pos _).le (by norm_num)).trans_eq (one_mul _)))
    simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using hi
  have hfactor : 0 ≤ Real.exp d * (1 - a) := mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr ha1)
  have hscale := mul_le_mul_of_nonneg_right hlow hfactor
  apply (mul_le_mul_iff_left₀ hpos).mp
  have heq : (1 - hyperbolicRadialVolume 1 d a / hyperbolicRadialVolume 1 d 1) *
      hyperbolicRadialVolume 1 d 1 =
      hyperbolicRadialVolume 1 d 1 - hyperbolicRadialVolume 1 d a := by
    field_simp
  rw [heq]
  nlinarith only [hgap, hscale]
end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
