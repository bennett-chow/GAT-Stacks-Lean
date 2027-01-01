/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Cauchy–Schwarz for a positive density and its reciprocal -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set
namespace RicciFlow.Analysis.Integration.Measure

/-- The measure squared is bounded by the product of the integrals of a
positive integrable density and its integrable reciprocal. -/
theorem measureReal_sq_le_integral_mul_integral_inv
    {X : Type*} [MeasurableSpace X] (μ : Measure X) {a : X → ℝ}
    (ha : ∀ᵐ x ∂μ, 0 < a x) (hi : Integrable a μ)
    (hinv : Integrable (fun x => (a x)⁻¹) μ) :
    (μ.real univ) ^ 2 ≤ (∫ x, a x ∂μ) * (∫ x, (a x)⁻¹ ∂μ) := by
  have hm := Real.continuous_sqrt.comp_aestronglyMeasurable hi.aestronglyMeasurable
  have hmi := Real.continuous_sqrt.comp_aestronglyMeasurable hinv.aestronglyMeasurable
  have hsq : Integrable (fun x => (Real.sqrt (a x)) ^ 2) μ := by
    apply hi.congr
    filter_upwards [ha] with x hx
    exact (Real.sq_sqrt hx.le).symm
  have hsqi : Integrable (fun x => (Real.sqrt ((a x)⁻¹)) ^ 2) μ := by
    apply hinv.congr
    filter_upwards [ha] with x hx
    exact (Real.sq_sqrt (inv_nonneg.mpr hx.le)).symm
  have hp : (2 : ℝ).HolderConjugate 2 := by
    rw [Real.holderConjugate_iff]
    norm_num
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg hp
    (Filter.Eventually.of_forall (fun x => Real.sqrt_nonneg (a x)))
    (Filter.Eventually.of_forall (fun x => Real.sqrt_nonneg ((a x)⁻¹)))
    (by simpa only [ENNReal.ofReal_ofNat] using (memLp_two_iff_integrable_sq hm).mpr hsq)
    (by simpa only [ENNReal.ofReal_ofNat] using (memLp_two_iff_integrable_sq hmi).mpr hsqi)
  have he : (∫ x, Real.sqrt (a x) * Real.sqrt ((a x)⁻¹) ∂μ) = μ.real univ := by
    calc
      _ = ∫ _ : X, (1 : ℝ) ∂μ := by
        apply integral_congr_ae
        filter_upwards [ha] with x hx
        rw [← Real.sqrt_mul hx.le, mul_inv_cancel₀ hx.ne', Real.sqrt_one]
      _ = _ := by simp only [integral_const, smul_eq_mul, mul_one]
  have he1 : (∫ x, (Real.sqrt (a x)) ^ (2 : ℝ) ∂μ) = ∫ x, a x ∂μ := by
    apply integral_congr_ae
    filter_upwards [ha] with x hx
    rw [Real.rpow_two, Real.sq_sqrt hx.le]
  have he2 : (∫ x, (Real.sqrt ((a x)⁻¹)) ^ (2 : ℝ) ∂μ) = ∫ x, (a x)⁻¹ ∂μ := by
    apply integral_congr_ae
    filter_upwards [ha] with x hx
    rw [Real.rpow_two, Real.sq_sqrt (inv_nonneg.mpr hx.le)]
  rw [he, he1, he2, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at h
  have h1 : 0 ≤ ∫ x, a x ∂μ := integral_nonneg_of_ae (ha.mono (fun _ hx => hx.le))
  have h2 : 0 ≤ ∫ x, (a x)⁻¹ ∂μ :=
    integral_nonneg_of_ae (ha.mono (fun _ hx => inv_nonneg.mpr hx.le))
  have hh := (sq_le_sq₀ measureReal_nonneg
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mpr h
  simpa only [mul_pow, Real.sq_sqrt h1, Real.sq_sqrt h2] using hh

end RicciFlow.Analysis.Integration.Measure
