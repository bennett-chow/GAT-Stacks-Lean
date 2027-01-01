/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.ODE.EulerIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Differentiating Euler primitives through the singular origin -/

noncomputable section
open MeasureTheory Filter
open scoped Topology

namespace EulerIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- A continuous forcing gives the genuine two-sided derivative at zero. -/
theorem hasDerivAt_primitive_zero {l : ℝ} (hl : 0 ≤ l) {F : ℝ → E}
    (hF : Continuous F) : HasDerivAt (primitive l F) ((l + 1)⁻¹ • F 0) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have h := ((continuous_average hl hF).tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  rw [average_zero hl] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : t ≠ 0 := ht
  simp [primitive, smul_smul, ht']

private theorem hasDerivAt_abs_rpow {l s : ℝ} (hs : s ≠ 0) :
    HasDerivAt (fun t : ℝ => |t| ^ l) ((l / s) * |s| ^ l) s := by
  have h := (Real.hasDerivAt_rpow_const (p := l)
    (Or.inl (abs_ne_zero.mpr hs))).comp s (hasDerivAt_abs hs)
  apply h.congr_deriv
  rw [Real.rpow_sub_one (abs_ne_zero.mpr hs)]
  rcases lt_or_gt_of_ne hs with hn | hp
  · rw [abs_of_neg hn, sign_neg hn]
    simp only [SignType.coe_neg, SignType.coe_one]
    field_simp
  · rw [abs_of_pos hp, sign_pos hp]
    simp only [SignType.coe_one, mul_one]
    ring

/-- Off zero, the integrating factor yields the actual derivative without
requiring a derivative of the forcing. -/
theorem hasDerivAt_primitive_of_ne {l : ℝ} (hl : 0 ≤ l) {F : ℝ → E}
    (hF : Continuous F) {s : ℝ} (hs : s ≠ 0) :
    HasDerivAt (primitive l F) (F s - l • average l F s) s := by
  have hc : Continuous (fun t : ℝ => |t| ^ l • F t) :=
    ((Real.continuous_rpow_const hl).comp continuous_abs).smul hF
  have hi := intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable 0 s) (hc.stronglyMeasurableAtFilter volume (𝓝 s)) hc.continuousAt
  have hd := (hasDerivAt_abs_rpow (l := -l) hs).smul hi
  have hEq : primitive l F =ᶠ[𝓝 s]
      fun t : ℝ => |t| ^ (-l) • ∫ u in (0 : ℝ)..t, |u| ^ l • F u := by
    filter_upwards [eventually_ne_nhds hs] with t ht
    exact primitive_eq_abs_rpow_integral l F ht
  apply (hd.congr_of_eventuallyEq hEq).congr_deriv
  rw [← abs_rpow_smul_primitive l F s, primitive]
  simp only [smul_smul]
  have hr : |s| ^ (-l) * |s| ^ l = 1 := by
    rw [← Real.rpow_add (abs_pos.mpr hs)]
    simp
  have ha : ((-l / s) * |s| ^ (-l)) * (|s| ^ l * s) = -l := by
    calc
      _ = (-l / s) * (|s| ^ (-l) * |s| ^ l) * s := by ring
      _ = -l := by rw [hr]; field_simp
  rw [hr, ha, one_smul, neg_smul, sub_eq_add_neg]

/-- The Euler primitive is differentiable everywhere, including the singular
origin, for every continuous forcing. -/
theorem hasDerivAt_primitive {l : ℝ} (hl : 0 ≤ l) {F : ℝ → E}
    (hF : Continuous F) (s : ℝ) :
    HasDerivAt (primitive l F) (F s - l • average l F s) s := by
  by_cases hs : s = 0
  · subst s
    convert hasDerivAt_primitive_zero hl hF using 1
    rw [average_zero hl, smul_smul]
    calc
      _ = (1 - l * (l + 1)⁻¹) • F 0 := by rw [sub_smul, one_smul]
      _ = (l + 1)⁻¹ • F 0 := by
        congr 1
        field_simp
        ring
  · exact hasDerivAt_primitive_of_ne hl hF hs

/-- The regularized integral solves the scalar Euler equation on both sides
and at zero, using its actual derivative. -/
theorem primitive_euler_equation {l : ℝ} (hl : 0 ≤ l) {F : ℝ → E}
    (hF : Continuous F) (s : ℝ) :
    s • deriv (primitive l F) s + l • primitive l F s = s • F s := by
  rw [(hasDerivAt_primitive hl hF s).deriv, primitive, smul_sub, smul_comm l s]
  exact sub_add_cancel _ _

end EulerIntegral
