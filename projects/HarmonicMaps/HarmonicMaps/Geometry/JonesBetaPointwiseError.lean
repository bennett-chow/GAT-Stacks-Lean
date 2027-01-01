/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.JonesBetaCompetitor
import Mathlib.MeasureTheory.Integral.Lebesgue.Add


/-! # A retained affine plane with a pointwise error

Integrate the actual competitor bound against an arbitrary spatial measure.
The constant error is multiplied by the ball mass. Extended integrals avoid
any unproved finite-mass or integrability assumptions on the fitting measure.
-/
open Set Metric MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace MeasureTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [OpensMeasurableSpace E]

/-- A pointwise affine fit with an additive error gives an extended integral
bound for the retained plane and every measure, including infinite mass. -/
theorem Measure.lintegral_infDist_sq_le_of_scaled_affine_fit
    (μ : Measure E) (x : E) (r : ℝ) (Q : AffineSubspace ℝ E)
    {A D b : ℝ} (hA : 0 < A) (hD : 0 ≤ D) (f : E → ℝ)
    (hfit : ∀ y ∈ ball x r, A * infDist y (Q : Set E) ^ 2 ≤ D * f y + b) :
    (∫⁻ y in ball x r, ENNReal.ofReal (infDist y (Q : Set E) ^ 2) ∂μ) ≤
      ENNReal.ofReal (A⁻¹) *
        (ENNReal.ofReal D * (∫⁻ y in ball x r, ENNReal.ofReal (f y) ∂μ) +
          ENNReal.ofReal b * μ (ball x r)) := by
  have hpoint (y : E) (hy : y ∈ ball x r) :
      ENNReal.ofReal (infDist y (Q : Set E) ^ 2) ≤
        ENNReal.ofReal (A⁻¹) *
          (ENNReal.ofReal D * ENNReal.ofReal (f y) + ENNReal.ofReal b) := by
    have hh : infDist y (Q : Set E) ^ 2 ≤ A⁻¹ * (D * f y + b) := by
      rw [← div_eq_inv_mul]
      apply (le_div_iff₀ hA).mpr
      simpa only [mul_comm] using hfit y hy
    calc
      _ ≤ ENNReal.ofReal (A⁻¹ * (D * f y + b)) := ENNReal.ofReal_le_ofReal hh
      _ = ENNReal.ofReal (A⁻¹) * ENNReal.ofReal (D * f y + b) :=
        ENNReal.ofReal_mul (inv_nonneg.mpr hA.le)
      _ ≤ ENNReal.ofReal (A⁻¹) *
          (ENNReal.ofReal (D * f y) + ENNReal.ofReal b) :=
        mul_le_mul_right ENNReal.ofReal_add_le _
      _ = _ := by rw [ENNReal.ofReal_mul hD]
  calc
    _ ≤ ∫⁻ y in ball x r, ENNReal.ofReal (A⁻¹) *
          (ENNReal.ofReal D * ENNReal.ofReal (f y) + ENNReal.ofReal b) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := μ) measurableSet_ball] with y hy
      exact hpoint y hy
    _ = _ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_add_right _ measurable_const,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_const, Measure.restrict_apply_univ]

/-- A dimensionless pointwise fit has the correct radius-to-the-minus-k
normalization after integration, including the mass multiplying its error. -/
theorem Measure.normalized_affine_fit_le_of_pointwise
    (μ : Measure E) (k : ℕ) (x : E) {r : ℝ} (hr : 0 < r)
    (Q : AffineSubspace ℝ E)
    {C D b : ℝ} (hC : 0 < C) (hD : 0 ≤ D) (f : E → ℝ)
    (hfit : ∀ y ∈ ball x r,
      C * (infDist y (Q : Set E) ^ 2 / r ^ 2) ≤ D * f y + b) :
    (ENNReal.ofReal r)⁻¹ ^ (k + 2) *
      (∫⁻ y in ball x r, ENNReal.ofReal (infDist y (Q : Set E) ^ 2) ∂μ) ≤
      (ENNReal.ofReal r)⁻¹ ^ k * ENNReal.ofReal (C⁻¹) *
        (ENNReal.ofReal D * (∫⁻ y in ball x r, ENNReal.ofReal (f y) ∂μ) +
          ENNReal.ofReal b * μ (ball x r)) := by
  have hfit' (y : E) (hy : y ∈ ball x r) :
      (C / r ^ 2) * infDist y (Q : Set E) ^ 2 ≤ D * f y + b := by
    simpa only [div_mul_eq_mul_div, mul_div_assoc] using hfit y hy
  have hh := mul_le_mul_right
    (μ.lintegral_infDist_sq_le_of_scaled_affine_fit x r Q
      (div_pos hC (sq_pos_of_pos hr)) hD f hfit')
    ((ENNReal.ofReal r)⁻¹ ^ (k + 2))
  have hcoef : (ENNReal.ofReal r)⁻¹ ^ (k + 2) * ENNReal.ofReal ((C / r ^ 2)⁻¹) =
      (ENNReal.ofReal r)⁻¹ ^ k * ENNReal.ofReal (C⁻¹) := by
    rw [← ENNReal.ofReal_inv_of_pos hr,
      ← ENNReal.ofReal_pow (inv_nonneg.mpr hr.le),
      ← ENNReal.ofReal_mul (pow_nonneg (inv_nonneg.mpr hr.le) _),
      ← ENNReal.ofReal_pow (inv_nonneg.mpr hr.le),
      ← ENNReal.ofReal_mul (pow_nonneg (inv_nonneg.mpr hr.le) _)]
    congr 1
    rw [inv_div, pow_add]
    field_simp
  rwa [← mul_assoc, hcoef] at hh

end MeasureTheory
end
