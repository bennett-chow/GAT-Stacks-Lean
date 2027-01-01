/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-! Extended nonnegative integral bounds for absolutely continuous
real functions, without a finite-mass assumption on the majorant. -/

open Set Filter MeasureTheory
open scoped ENNReal
namespace RicciFlow.Analysis.Estimates

/-- Absolute continuity permits integrating an a.e. derivative majorant
as an extended nonnegative integral, without requiring finite majorant mass. -/
theorem enorm_sub_le_lintegral_of_absolutelyContinuousOnInterval
    {f : ℝ → ℝ} {a b : ℝ} (hf : AbsolutelyContinuousOnInterval f a b)
    (hab : a ≤ b) {G : ℝ → ℝ≥0∞}
    (hG : ∀ᵐ t ∂volume.restrict (Icc a b), ‖deriv f t‖ₑ ≤ G t) :
    ‖f b - f a‖ₑ ≤ ∫⁻ t in Icc a b, G t := by
  rw [← hf.integral_deriv_eq_sub, intervalIntegral.integral_of_le hab,
    restrict_Ioc_eq_restrict_Icc]
  exact (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono_ae hG)
end RicciFlow.Analysis.Estimates
