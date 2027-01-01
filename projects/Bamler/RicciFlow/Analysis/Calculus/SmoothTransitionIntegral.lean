/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Exact finite-interval integrals of a smooth threshold

A threshold spanning both constant regions has an affine level integral and
unit integrated derivative. These formulas include a constant underlying input.
-/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal NNReal ContDiff

namespace Real.smoothTransition

/-- The level integral across both constant regions is affine in the upper endpoint. -/
theorem intervalIntegral_of_spanning {a b : ℝ} (ha : a ≤ 0) (hb : 1 ≤ b) :
    (∫ r in a..b, Real.smoothTransition r) =
      b - 1 + ∫ r in (0 : ℝ)..1, Real.smoothTransition r := by
  have h0 : (∫ r in a..0, Real.smoothTransition r) = 0 := by
    calc
      _ = ∫ _ in a..(0 : ℝ), (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro r hr
        rw [uIcc_of_le ha] at hr
        exact Real.smoothTransition.zero_of_nonpos hr.2
      _ = 0 := by simp
  have h1 : (∫ r in (1 : ℝ)..b, Real.smoothTransition r) = b - 1 := by
    calc
      _ = ∫ _ in (1 : ℝ)..b, (1 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro r hr
        rw [uIcc_of_le hb] at hr
        exact Real.smoothTransition.one_of_one_le hr.1
      _ = b - 1 := by simp
  have hc := Real.smoothTransition.continuous
  have h01 := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) a 0) (hc.intervalIntegrable 0 1)
  have h1b := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) a 1) (hc.intervalIntegrable 1 b)
  linarith

/-- Exact integral of a threshold whose full transition lies in the level interval. -/
theorem intervalIntegral_scaled {ε L U z : ℝ} (hε : 0 < ε)
    (hL : L + ε ≤ z) (hU : z ≤ U) :
    (∫ r in L..U, Real.smoothTransition ((z-r)/ε)) =
      z-L+ε*((∫ r in (0 : ℝ)..1, Real.smoothTransition r)-1) := by
  have h0 : (z-U)/ε ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hU) hε.le
  have h1 : 1 ≤ (z-L)/ε := (le_div_iff₀ hε).mpr (by linarith)
  calc
    _ = ε * ∫ r in (z-U)/ε..(z-L)/ε, Real.smoothTransition r := by
      simp only [sub_div]
      exact intervalIntegral.integral_comp_sub_div Real.smoothTransition hε.ne' (z/ε)
    _ = _ := by rw [intervalIntegral_of_spanning h0 h1]; field_simp; ring

/-- The scaled threshold derivative has unit mass across the full transition. -/
theorem intervalIntegral_scaled_deriv {ε L U z : ℝ} (hε : 0 < ε)
    (hL : L + ε ≤ z) (hU : z ≤ U) :
    (∫ r in L..U, deriv Real.smoothTransition ((z-r)/ε) / ε) = 1 := by
  have hdiff : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff (n := ⊤)
  have h0 : (z-U)/ε ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hU) hε.le
  have h1 : 1 ≤ (z-L)/ε := (le_div_iff₀ hε).mpr (by linarith)
  have hint : (∫ r in (z-U)/ε..(z-L)/ε, deriv Real.smoothTransition r) = 1 := by
    rw [intervalIntegral.integral_deriv_eq_sub
      (fun r _ => hdiff.differentiable (by norm_num) r)
      ((hdiff.continuous_deriv (by norm_num)).intervalIntegrable _ _),
      Real.smoothTransition.one_of_one_le h1, Real.smoothTransition.zero_of_nonpos h0]
    norm_num
  calc
    _ = (∫ r in L..U, deriv Real.smoothTransition ((z-r)/ε)) / ε :=
      by simp only [div_eq_mul_inv, intervalIntegral.integral_mul_const]
    _ = (ε * ∫ r in (z-U)/ε..(z-L)/ε, deriv Real.smoothTransition r) / ε := by
      congr 1
      simp only [sub_div]
      exact intervalIntegral.integral_comp_sub_div (deriv Real.smoothTransition) hε.ne' (z/ε)
    _ = 1 := by rw [hint]; simp [hε.ne']

end Real.smoothTransition
