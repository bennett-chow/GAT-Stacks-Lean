/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.MetricVariance.Moments
import Mathlib.Tactic.Linarith

/-!
# Fixed-center second moments from mass in a ball

A ball carrying at least half of a probability measure anchors its second
moment: the moment about the ball center is bounded by twice the squared radius
plus four times the self-variance. Extended moments are retained throughout.
-/

open scoped ENNReal

namespace MeasureTheory

/-- A ball of mass at least one half controls the second moment about its center.
The mass hypothesis itself forces the radius to be positive. -/
theorem metricVariance_dirac_le_of_half_le_measure_ball
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] (μ : Measure X) [IsProbabilityMeasure μ]
    (x : X) (R : ℝ) (hball : (1 / 2 : ℝ≥0∞) ≤ μ (Metric.ball x R)) :
    metricVariance (Measure.dirac x) μ ≤
      2 * ENNReal.ofReal R ^ 2 + 4 * metricVariance μ μ := by
  let A : ℝ≥0∞ := 2 * ENNReal.ofReal R ^ 2
  let V := metricVariance μ μ
  let M := metricVariance (Measure.dirac x) μ
  let B := Metric.ball x R
  have hlocal (z : X) (hz : z ∈ B) : M ≤ A + 2 * metricVariance (Measure.dirac z) μ := by
    have hz' : dist x z < R := by simpa only [B, Metric.mem_ball, dist_comm] using hz
    have hR : 0 ≤ R := (dist_nonneg.trans hz'.le)
    have hd (y : X) : edist x y ^ 2 ≤ A + 2 * edist z y ^ 2 := by
      have hxy : dist x y ≤ R + dist z y :=
        (dist_triangle x z y).trans (add_le_add hz'.le le_rfl)
      have hs := (sq_le_sq₀ dist_nonneg (add_nonneg hR dist_nonneg)).mpr hxy
      have hr : dist x y ^ 2 ≤ 2 * R ^ 2 + 2 * dist z y ^ 2 := by
        nlinarith [sq_nonneg (R - dist z y)]
      have hh := ENNReal.ofReal_le_ofReal hr
      simpa [A, ENNReal.ofReal_add, ENNReal.ofReal_mul, ENNReal.ofReal_pow,
        dist_nonneg, sq_nonneg, hR, ← edist_dist] using hh
    calc
      M ≤ ∫⁻ y, A + 2 * edist z y ^ 2 ∂μ := by
        dsimp [M]
        rw [metricVariance_dirac_left]
        exact lintegral_mono hd
      _ = A + 2 * metricVariance (Measure.dirac z) μ := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_const_mul' 2 _ (by norm_num), metricVariance_dirac_left]
  have hi : M * μ B ≤ A * μ B + 2 * V := by
    calc
      M * μ B = ∫⁻ z in B, M ∂μ := by simp
      _ ≤ ∫⁻ z in B, A + 2 * metricVariance (Measure.dirac z) μ ∂μ :=
        lintegral_mono_ae ((ae_restrict_mem measurableSet_ball).mono hlocal)
      _ = A * μ B + 2 * ∫⁻ z in B, metricVariance (Measure.dirac z) μ ∂μ := by
        rw [lintegral_add_left measurable_const, lintegral_const_mul _
          (measurable_metricVariance_dirac_left μ)]
        simp
      _ ≤ A * μ B + 2 * V := by
        apply add_le_add le_rfl
        refine mul_le_mul le_rfl ?_ bot_le bot_le
        have hv : V = ∫⁻ z, metricVariance (Measure.dirac z) μ ∂μ := by
          simp only [metricVariance_dirac_left]
          rfl
        rw [hv]
        exact lintegral_mono' Measure.restrict_le_self le_rfl
  have hhalf : (4 : ℝ≥0∞) * (1 / 2) = 2 := by
    rw [one_div, show (4 : ℝ≥0∞) = 2 * 2 by norm_num, mul_assoc,
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num), mul_one]
  have htwo : (2 : ℝ≥0∞) ≤ 4 * μ B := by
    rw [← hhalf]
    exact mul_le_mul le_rfl hball bot_le bot_le
  have hv : 2 * V ≤ 4 * V * μ B := by
    simpa only [mul_assoc, mul_comm, mul_left_comm] using
      mul_le_mul htwo (le_rfl : V ≤ V) bot_le bot_le
  have hfinal : M * μ B ≤ (A + 4 * V) * μ B := by
    calc
      _ ≤ A * μ B + 2 * V := hi
      _ ≤ A * μ B + 4 * V * μ B := add_le_add le_rfl hv
      _ = _ := (add_mul _ _ _).symm
  have hb : μ B ≠ 0 := ne_of_gt (lt_of_lt_of_le
    (ENNReal.div_pos (by norm_num) (by norm_num) : (0 : ℝ≥0∞) < 1 / 2) hball)
  exact (ENNReal.mul_le_mul_iff_left hb (measure_ne_top μ B)).mp hfinal

end MeasureTheory
