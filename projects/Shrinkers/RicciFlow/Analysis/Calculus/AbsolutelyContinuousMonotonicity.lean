/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-! # Monotonicity from an almost-everywhere derivative sign

Absolute continuity rules out a singular part in the variation. This permits
derivative inequalities to be integrated across exceptional points, such as
critical values in the shrinking-soliton sublevel-volume argument.
-/

set_option autoImplicit false
open Set MeasureTheory

namespace AbsolutelyContinuousOnInterval

/-- An absolutely continuous real function with nonnegative derivative almost
everywhere on its interval is monotone there. -/
theorem monotoneOn_of_deriv_nonneg_ae {f : ℝ → ℝ} {a b : ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b)
    (hd : ∀ᵐ x, x ∈ uIcc a b → 0 ≤ deriv f x) : MonotoneOn f (uIcc a b) := by
  intro x hx y hy hxy
  have hsub : Icc x y ⊆ uIcc a b := Icc_subset_Icc hx.1 hy.2
  have hxyac : AbsolutelyContinuousOnInterval f x y :=
    hf.mono (by simpa only [uIcc_of_le hxy] using hsub)
  apply sub_nonneg.mp
  rw [← hxyac.integral_deriv_eq_sub]
  apply intervalIntegral.integral_nonneg_of_ae_restrict hxy
  change ∀ᵐ t ∂volume.restrict (Icc x y), 0 ≤ deriv f t
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [hd] with t ht htm
  exact ht (hsub htm)

/-- The nonpositive-derivative version, retaining absolute continuity at all
exceptional points of the interval. -/
theorem antitoneOn_of_deriv_nonpos_ae {f : ℝ → ℝ} {a b : ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b)
    (hd : ∀ᵐ x, x ∈ uIcc a b → deriv f x ≤ 0) : AntitoneOn f (uIcc a b) := by
  have hn := hf.neg.monotoneOn_of_deriv_nonneg_ae (by
    filter_upwards [hd] with x hx hxm
    simpa only [deriv.neg, neg_nonneg] using hx hxm)
  intro x hx y hy hxy
  simpa only [Pi.neg_apply, neg_le_neg_iff] using hn hx hy hxy

end AbsolutelyContinuousOnInterval
