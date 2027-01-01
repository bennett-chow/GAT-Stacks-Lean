/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.Integral.PowerHolder
import RicciFlow.MeasureTheory.Integral.SqrtProducts

/-! # First-moment interpolation and squared-function power norms -/

set_option autoImplicit false
noncomputable section
open MeasureTheory

namespace MeasureTheory

/-- Squaring a real function doubles its exponent and squares its power norm.
The identity includes zeros and respects the real seminorm's totalization. -/
theorem lpNorm_sq_eq_sq_lpNorm_double
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ}
    (hf : AEStronglyMeasurable f μ) {p : ℝ} (hp : 0 < p) :
    lpNorm (fun x => f x ^ 2) (ENNReal.ofReal p) μ =
      (lpNorm f (ENNReal.ofReal (2 * p)) μ) ^ 2 := by
  have hf2 : AEStronglyMeasurable (fun x => f x ^ 2) μ := hf.pow 2
  rw [lpNorm_eq_integral_norm_rpow_toReal (by positivity) ENNReal.ofReal_ne_top hf2,
    lpNorm_eq_integral_norm_rpow_toReal (by positivity) ENNReal.ofReal_ne_top hf,
    ENNReal.toReal_ofReal hp.le, ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * p)]
  have he (x : X) : ‖f x ^ 2‖ ^ p = ‖f x‖ ^ (2 * p) := by
    rw [norm_pow, ← Real.rpow_two, ← Real.rpow_mul (norm_nonneg _)]
  simp_rw [he]
  rw [← Real.rpow_two, ← Real.rpow_mul (integral_nonneg (fun x =>
    Real.rpow_nonneg (norm_nonneg _) (2 * p)))]
  congr 1
  field_simp

/-- Cauchy--Schwarz interpolates the p-th moment between the first and
(2p-1)-st moments, including p=1 and zeros of the function. -/
theorem integral_rpow_le_sqrt_first_mul_sqrt_higher
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ}
    {p : ℝ} (hp : 1 ≤ p) (hf : Integrable f μ)
    (hq : Integrable (fun x => f x ^ (2 * p - 1)) μ) (h0 : ∀ x, 0 ≤ f x) :
    (∫ x, f x ^ p ∂μ) ≤ Real.sqrt (∫ x, f x ∂μ) *
      Real.sqrt (∫ x, f x ^ (2 * p - 1) ∂μ) := by
  have he (x : X) : Real.sqrt (f x) * Real.sqrt (f x ^ (2 * p - 1)) = f x ^ p := by
    by_cases hx : f x = 0
    · simp only [hx, Real.sqrt_zero, zero_mul,
        Real.zero_rpow (show p ≠ 0 by linarith only [hp])]
    · have hxpos : 0 < f x := lt_of_le_of_ne (h0 x) (Ne.symm hx)
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (h0 x),
        ← Real.rpow_add hxpos]
      congr 1
      ring
  have hh := integral_sqrt_mul_sqrt_le hf hq h0
    (fun x => Real.rpow_nonneg (h0 x) (2 * p - 1))
  simpa only [he] using hh

end MeasureTheory
