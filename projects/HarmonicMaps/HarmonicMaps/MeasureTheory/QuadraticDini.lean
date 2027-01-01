/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# quadratic decay is square-Dini integrable

The measure is the actual logarithmic measure `dr/r` already used by the
geometric-shell comparison. No measurability of the bounded integrand is
assumed: monotonicity of the lower integral is sufficient. The exact polynomial
majorant is integrated, rather than assuming its Dini bound.
-/

open Set MeasureTheory
open scoped NNReal ENNReal
noncomputable section
namespace MeasureTheory

private theorem lintegral_ofReal_id_Ioc {R : ℝ} (hR : 0 ≤ R) :
    (∫⁻ r in Ioc 0 R, ENNReal.ofReal r) = ENNReal.ofReal (R ^ 2 / 2) := by
  have hi : IntegrableOn (fun r : ℝ => r) (Ioc 0 R) :=
    continuous_id.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hn : 0 ≤ᵐ[volume.restrict (Ioc 0 R)] (fun r : ℝ => r) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact hr.1.le
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn,
    ← intervalIntegral.integral_of_le hR, integral_id]
  simp only [zero_pow (by norm_num : 2 ≠ 0), sub_zero]

/-- A quadratic upper bound implies the exact square-Dini upper estimate,
with the measure `dr/r`. The bounded function may be nonmeasurable and the
coefficient may be infinite. -/
theorem lintegral_invDensity_le_of_quadratic_bound
    {R : ℝ} (hR : 0 ≤ R) (C : ℝ≥0∞) (F : ℝ → ℝ≥0∞)
    (hF : ∀ r ∈ Ioo 0 R, F r ≤ C * ENNReal.ofReal (r ^ 2)) :
    (∫⁻ r in Ioo 0 R, F r
      ∂(volume.withDensity (fun r : ℝ => ENNReal.ofReal r⁻¹))) ≤
        C * ENNReal.ofReal (R ^ 2 / 2) := by
  calc
    (∫⁻ r in Ioo 0 R, F r
        ∂(volume.withDensity (fun r : ℝ => ENNReal.ofReal r⁻¹))) ≤
        ∫⁻ r in Ioo 0 R, C * ENNReal.ofReal (r ^ 2)
          ∂(volume.withDensity (fun r : ℝ => ENNReal.ofReal r⁻¹)) :=
      setLIntegral_mono' measurableSet_Ioo hF
    _ = ∫⁻ r in Ioo 0 R, C * ENNReal.ofReal r := by
      rw [setLIntegral_withDensity_eq_setLIntegral_mul volume
        (by fun_prop) (by fun_prop) measurableSet_Ioo]
      apply setLIntegral_congr_fun measurableSet_Ioo
      intro r hr
      change ENNReal.ofReal r⁻¹ * (C * ENNReal.ofReal (r ^ 2)) = _
      rw [mul_left_comm, ← ENNReal.ofReal_mul (inv_nonneg.mpr hr.1.le)]
      congr 2
      field_simp
    _ = C * ENNReal.ofReal (R ^ 2 / 2) := by
      rw [lintegral_const_mul C (by fun_prop), restrict_Ioo_eq_restrict_Ioc,
        lintegral_ofReal_id_Ioc hR]

/-- For a measurable extended nonnegative function with finite quadratic
coefficient, the lower-integral estimate also supplies the ordinary integral
and its integrability. No infinite value is silently converted to zero. -/
theorem integral_invDensity_le_of_quadratic_bound
    {R : ℝ} (hR : 0 ≤ R) (C : ℝ≥0) (F : ℝ → ℝ≥0∞) (hFm : Measurable F)
    (hF : ∀ r ∈ Ioo 0 R, F r ≤ (C : ℝ≥0∞) * ENNReal.ofReal (r ^ 2)) :
    IntegrableOn (fun r => (F r).toReal) (Ioo 0 R)
        (volume.withDensity (fun r : ℝ => ENNReal.ofReal r⁻¹)) ∧
      (∫ r in Ioo 0 R, (F r).toReal
        ∂(volume.withDensity (fun r : ℝ => ENNReal.ofReal r⁻¹))) ≤
          (C : ℝ) * (R ^ 2 / 2) := by
  let μ : Measure ℝ := volume.withDensity (fun r : ℝ => ENNReal.ofReal r⁻¹)
  have hb := lintegral_invDensity_le_of_quadratic_bound hR C F hF
  have hfinite : (∫⁻ r in Ioo 0 R, F r ∂μ) ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top) hb
  have hfae : ∀ᵐ r ∂μ.restrict (Ioo 0 R), F r < ∞ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    exact (hF r hr).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top)
  refine ⟨integrable_toReal_of_lintegral_ne_top hFm.aemeasurable hfinite, ?_⟩
  rw [integral_toReal hFm.aemeasurable hfae]
  have hh := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top) hb
  have hR2 : 0 ≤ R ^ 2 / 2 := div_nonneg (sq_nonneg R) (by norm_num)
  simpa only [μ, ENNReal.toReal_mul, ENNReal.coe_toReal,
    ENNReal.toReal_ofReal hR2] using hh

end MeasureTheory
