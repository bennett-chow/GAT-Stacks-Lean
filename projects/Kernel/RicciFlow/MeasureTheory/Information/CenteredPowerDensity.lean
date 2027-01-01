/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.SpecialFunctions.PowerConvexity
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!+# Centered moments controlled by power excess

For a nonnegative function on a probability space, the Jensen deficit of a
real power with exponent at least two controls its centered moment. Applied
to a normalized density, a power-moment bound close to one gives a small
moment of its difference from one. `MemLp` records actual finite moments;
the bounds are not statements about totalized nonintegrable integrals.
-/

set_option autoImplicit false

open scoped ENNReal

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
  {f : α → ℝ} {p : ℝ}

/-- The integrated power tangent inequality, at any nonnegative constant center. -/
theorem MemLp.integral_abs_sub_rpow_le (hf : MemLp f (ENNReal.ofReal p) μ)
    (hf0 : 0 ≤ᵐ[μ] f) (hp : 2 ≤ p) {c : ℝ} (hc : 0 ≤ c) :
    (∫ x, |f x - c| ^ p ∂μ) ≤ (∫ x, f x ^ p ∂μ) - c ^ p -
      p * c ^ (p - 1) * ((∫ x, f x ∂μ) - c) := by
  have hp0 : 0 ≤ p := by linarith
  have hfi : Integrable f μ := hf.integrable (by
    exact ENNReal.one_le_ofReal.mpr (by linarith))
  have hfnorm : Integrable (fun x => |f x| ^ p) μ := by
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hp0] using hf.integrable_norm_rpow'
  have hfp : Integrable (fun x => f x ^ p) μ := hfnorm.congr (by
    filter_upwards [hf0] with x hx
    rw [abs_of_nonneg hx])
  have hcenter : Integrable (fun x => |f x - c| ^ p) μ := by
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hp0, Pi.sub_apply] using
      (hf.sub (memLp_const c)).integrable_norm_rpow'
  have hupper := (hfp.sub (integrable_const (c ^ p))).sub
    ((hfi.sub (integrable_const c)).const_mul (p * c ^ (p - 1)))
  have h := integral_mono_ae hcenter hupper (by
    filter_upwards [hf0] with x hx
    exact Real.abs_sub_rpow_le_bregman hx hc hp)
  change (∫ x, |f x - c| ^ p ∂μ) ≤
    (∫ x, f x ^ p - c ^ p - p * c ^ (p - 1) * (f x - c) ∂μ) at h
  erw [integral_sub (hfp.sub (integrable_const (c ^ p)))
      ((hfi.sub (integrable_const c)).const_mul (p * c ^ (p - 1))),
    integral_sub hfp (integrable_const (c ^ p)), integral_const_mul,
    integral_sub hfi (integrable_const c)] at h
  simpa only [integral_const, probReal_univ, one_smul] using h

/-- The power Jensen deficit controls the centered moment of a nonnegative function. -/
theorem MemLp.integral_abs_sub_integral_rpow_le (hf : MemLp f (ENNReal.ofReal p) μ)
    (hf0 : 0 ≤ᵐ[μ] f) (hp : 2 ≤ p) :
    (∫ x, |f x - ∫ y, f y ∂μ| ^ p ∂μ) ≤
      (∫ x, f x ^ p ∂μ) - (∫ x, f x ∂μ) ^ p := by
  simpa only [sub_self, mul_zero, sub_zero] using
    hf.integral_abs_sub_rpow_le hf0 hp (integral_nonneg_of_ae hf0)

/-- A normalized density's centered moment is bounded by its power excess. -/
theorem MemLp.integral_abs_sub_one_rpow_le (hf : MemLp f (ENNReal.ofReal p) μ)
    (hf0 : 0 ≤ᵐ[μ] f) (hp : 2 ≤ p) (hfm : (∫ x, f x ∂μ) = 1) :
    (∫ x, |f x - 1| ^ p ∂μ) ≤ (∫ x, f x ^ p ∂μ) - 1 := by
  simpa only [hfm, Real.one_rpow] using hf.integral_abs_sub_integral_rpow_le hf0 hp

/-- An exponential power-moment comparison controls the centered density moment. -/
theorem MemLp.integral_abs_sub_one_rpow_le_exp (hf : MemLp f (ENNReal.ofReal p) μ)
    (hf0 : 0 ≤ᵐ[μ] f) (hp : 2 ≤ p) (hfm : (∫ x, f x ∂μ) = 1)
    {v : ℝ} (hv : (∫ x, f x ^ p ∂μ) ≤ Real.exp v) :
    (∫ x, |f x - 1| ^ p ∂μ) ≤ Real.exp v - 1 :=
  (hf.integral_abs_sub_one_rpow_le hf0 hp hfm).trans (sub_le_sub_right hv 1)

/-- A power-moment excess with exponent `C / T` yields an explicit inverse-time bound. -/
theorem MemLp.integral_abs_sub_one_rpow_le_exp_div (hf : MemLp f (ENNReal.ofReal p) μ)
    (hf0 : 0 ≤ᵐ[μ] f) (hp : 2 ≤ p) (hfm : (∫ x, f x ∂μ) = 1)
    {C T : ℝ} (hC : 0 ≤ C) (hT : 1 ≤ T)
    (hpower : (∫ x, f x ^ p ∂μ) ≤ Real.exp (C / T)) :
    (∫ x, |f x - 1| ^ p ∂μ) ≤ C * Real.exp C / T := by
  have hT0 : 0 < T := by linarith
  have hCT0 : 0 ≤ C / T := div_nonneg hC hT0.le
  have hCT : C / T ≤ C := div_le_self hC hT
  have h_exp : Real.exp (C / T) - 1 ≤ C / T * Real.exp (C / T) := by
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(C / T)))
      (Real.exp_pos (C / T)).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
    nlinarith
  calc
    (∫ x, |f x - 1| ^ p ∂μ) ≤ Real.exp (C / T) - 1 :=
      hf.integral_abs_sub_one_rpow_le_exp hf0 hp hfm hpower
    _ ≤ C / T * Real.exp (C / T) := h_exp
    _ ≤ C / T * Real.exp C :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hCT) hCT0
    _ = C * Real.exp C / T := by ring

end MeasureTheory
