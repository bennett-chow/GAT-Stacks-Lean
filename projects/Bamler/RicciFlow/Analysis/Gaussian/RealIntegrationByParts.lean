/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! # Integration by parts for the actual standard real Gaussian -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter
namespace RicciFlow.Analysis.Gaussian

/-- The actual variance-one Gaussian probability density has derivative -xφ. -/
theorem hasDerivAt_gaussianPDFReal_zero_one (x : ℝ) :
    HasDerivAt (gaussianPDFReal 0 1) (-x * gaussianPDFReal 0 1 x) x := by
  have h := ((((hasDerivAt_id x).pow 2).neg.div_const 2).exp).const_mul
    (Real.sqrt (2 * Real.pi))⁻¹
  convert h using 1
  · funext y
    simp [gaussianPDFReal]
  · simp [gaussianPDFReal]
    ring

private theorem integrable_mul_pdf {f : ℝ → ℝ} (hf : Integrable f (gaussianReal 0 1)) :
    Integrable (fun x => f x * gaussianPDFReal 0 1 x) := by
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero,
    integrable_withDensity_iff (measurable_gaussianPDF _ _)
      (Eventually.of_forall (fun x => gaussianPDF_lt_top (μ := 0) (v := 1) (x := x)))] at hf
  simpa only [toReal_gaussianPDF] using hf

/-- Gaussian integration by parts with explicit integrability hypotheses.
The boundary terms are discharged by integrability on the entire real line. -/
theorem integral_deriv_gaussianReal_zero_one {f : ℝ → ℝ}
    (hf : Differentiable ℝ f) (hfi : Integrable f (gaussianReal 0 1))
    (hdi : Integrable (deriv f) (gaussianReal 0 1))
    (hxi : Integrable (fun x => x * f x) (gaussianReal 0 1)) :
    ∫ x, deriv f x ∂gaussianReal 0 1 = ∫ x, x * f x ∂gaussianReal 0 1 := by
  have hi : Integrable (fun x => f x * (-x * gaussianPDFReal 0 1 x)) := by
    apply (integrable_mul_pdf hxi).neg.congr
    exact Eventually.of_forall fun x => by
      change -(x * f x * gaussianPDFReal 0 1 x) = _
      ring
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := f) (v := gaussianPDFReal 0 1) (u' := deriv f)
    (v' := fun x => -x * gaussianPDFReal 0 1 x)
    (fun x _ => (hf x).hasDerivAt) (fun x _ => hasDerivAt_gaussianPDFReal_zero_one x)
    hi (integrable_mul_pdf hdi) (integrable_mul_pdf hfi)
  have heq : (fun x => f x * (-x * gaussianPDFReal 0 1 x)) =
      fun x => -(x * f x * gaussianPDFReal 0 1 x) := by
    funext x
    ring
  rw [heq, integral_neg] at h
  have he := neg_injective h
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero,
    integral_gaussianReal_eq_integral_smul one_ne_zero]
  simpa only [smul_eq_mul, mul_comm] using he.symm

end RicciFlow.Analysis.Gaussian
