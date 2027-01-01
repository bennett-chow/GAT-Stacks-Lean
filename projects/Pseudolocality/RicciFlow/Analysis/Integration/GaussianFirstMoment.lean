/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.GaussianLargeRadiusBound

/-! # Gaussian first moments from large-radius volume growth -/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace RicciFlow.Analysis.Integration

private theorem distance_mul_gaussian_le {d c s : ℝ}
    (hc : 0 < c) (hs : 0 < s) :
    d * Real.exp (-d ^ 2 / (c * s ^ 2)) ≤
      (1 + 2 * c * s ^ 2) * Real.exp (-d ^ 2 / ((2 * c) * s ^ 2)) := by
  let y := d ^ 2 / (2 * c * s ^ 2)
  have hy : 0 ≤ y := by dsimp [y]; positivity
  have he : 1 ≤ Real.exp y := Real.one_le_exp_iff.mpr hy
  have hye : y ≤ Real.exp y := (le_add_of_nonneg_right zero_le_one).trans
    (Real.add_one_le_exp y)
  have hyid : (2 * c * s ^ 2) * y = d ^ 2 := by dsimp [y]; field_simp
  have hd' : d ≤ 1 + d ^ 2 := by nlinarith [sq_nonneg (d - 1)]
  have hde : d ≤ (1 + 2 * c * s ^ 2) * Real.exp y := by
    have h := mul_le_mul_of_nonneg_left hye (by positivity : 0 ≤ 2 * c * s ^ 2)
    rw [hyid] at h
    nlinarith
  calc
    _ ≤ ((1 + 2 * c * s ^ 2) * Real.exp y) *
        Real.exp (-d ^ 2 / (c * s ^ 2)) :=
      mul_le_mul_of_nonneg_right hde (Real.exp_pos _).le
    _ = _ := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      dsimp [y]
      field_simp
      ring

/-- A finite explicit first-moment bound uses volume growth only above the
Gaussian scale. No small-ball noncollapsing assumption is needed. -/
theorem lintegral_scaled_gaussian_first_moment_le
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (p : X) (n : ℕ) {C D c s S : ℝ}
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hc : 0 < c) (hs : 0 < s) (hsS : s ≤ S)
    (hball : ∀ r : ℝ, s ≤ r → μ (Metric.ball p r) ≤
      ENNReal.ofReal (C * r ^ n * Real.exp (D * r))) :
    ∫⁻ x, ENNReal.ofReal ((s ^ n)⁻¹ * dist p x *
      Real.exp (-dist p x ^ 2 / (c * s ^ 2))) ∂μ ≤
      ENNReal.ofReal ((1 + 2 * c * s ^ 2) * gaussianGrowthBound n C D (2 * c) S) := by
  have hG := lintegral_scaled_gaussian_le_of_large_ball_growth μ p n hC hD
    (by positivity : 0 < 2 * c) hs hsS hball
  calc
    _ ≤ ∫⁻ x, ENNReal.ofReal (1 + 2 * c * s ^ 2) *
        ENNReal.ofReal ((s ^ n)⁻¹ *
          Real.exp (-dist p x ^ 2 / ((2 * c) * s ^ 2))) ∂μ := by
      apply lintegral_mono
      intro x
      dsimp only
      rw [← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have h := mul_le_mul_of_nonneg_left (distance_mul_gaussian_le (d := dist p x) hc hs)
        (by positivity : 0 ≤ (s ^ n)⁻¹)
      nlinarith only [h]
    _ = ENNReal.ofReal (1 + 2 * c * s ^ 2) *
        ∫⁻ x, ENNReal.ofReal ((s ^ n)⁻¹ *
          Real.exp (-dist p x ^ 2 / ((2 * c) * s ^ 2))) ∂μ := by
      exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (1 + 2 * c * s ^ 2) *
        ENNReal.ofReal (gaussianGrowthBound n C D (2 * c) S) :=
      mul_le_mul_right hG _
    _ = _ := (ENNReal.ofReal_mul (by positivity)).symm

/-- The ball-volume denominator cancels against relative volume growth. The
result is uniform even when the scale ball has arbitrarily small positive volume. -/
theorem lintegral_relative_gaussian_first_moment_le
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (p : X) (n : ℕ) {V C D c s S : ℝ}
    (hV : 0 < V) (hC : 0 ≤ C) (hD : 0 ≤ D) (hc : 0 < c) (hs : 0 < s) (hsS : s ≤ S)
    (hball : ∀ r : ℝ, s ≤ r → μ (Metric.ball p r) ≤
      ENNReal.ofReal (V * C * (r / s) ^ n * Real.exp (D * r))) :
    ∫⁻ x, ENNReal.ofReal (V⁻¹ * dist p x *
      Real.exp (-dist p x ^ 2 / (c * s ^ 2))) ∂μ ≤
      ENNReal.ofReal ((1 + 2 * c * s ^ 2) * gaussianGrowthBound n C D (2 * c) S) := by
  have hball' (r : ℝ) (hr : s ≤ r) : μ (Metric.ball p r) ≤
      ENNReal.ofReal ((V * C / s ^ n) * r ^ n * Real.exp (D * r)) := by
    convert hball r hr using 1
    rw [div_pow]
    congr 1
    ring
  have hG := lintegral_scaled_gaussian_first_moment_le μ p n
    (C := V * C / s ^ n) (by positivity) hD hc hs hsS hball'
  have heq (x : X) : ENNReal.ofReal (V⁻¹ * dist p x *
      Real.exp (-dist p x ^ 2 / (c * s ^ 2))) =
      ENNReal.ofReal (s ^ n / V) * ENNReal.ofReal ((s ^ n)⁻¹ * dist p x *
        Real.exp (-dist p x ^ 2 / (c * s ^ 2))) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
  simp_rw [heq]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  calc
    _ ≤ ENNReal.ofReal (s ^ n / V) *
        ENNReal.ofReal ((1 + 2 * c * s ^ 2) *
          gaussianGrowthBound n (V * C / s ^ n) D (2 * c) S) :=
      mul_le_mul_right hG _
    _ = _ := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      unfold gaussianGrowthBound
      field_simp

end RicciFlow.Analysis.Integration
