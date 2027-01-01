/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-! # Monotonicity from an almost-everywhere derivative inequality -/
open MeasureTheory Set Filter

/-- A real absolutely continuous function with nonnegative derivative almost
everywhere on its interval is monotone there. -/
theorem AbsolutelyContinuousOnInterval.monotoneOn_of_deriv_nonneg_ae
    {f : ℝ → ℝ} {a b : ℝ} (hf : AbsolutelyContinuousOnInterval f a b)
    (hD : ∀ᵐ x ∂volume.restrict (uIcc a b), 0 ≤ deriv f x) :
    MonotoneOn f (uIcc a b) := by
  intro x hx y hy hxy
  have hsub := uIcc_subset_uIcc hx hy
  have hA := hf.mono hsub
  have hDxy : ∀ᵐ t ∂volume.restrict (Icc x y), 0 ≤ deriv f t :=
    ae_restrict_of_ae_restrict_of_subset (by simpa only [uIcc_of_le hxy] using hsub) hD
  have hn := intervalIntegral.integral_nonneg_of_ae_restrict hxy hDxy
  rw [hA.integral_deriv_eq_sub] at hn
  exact sub_nonneg.mp hn
