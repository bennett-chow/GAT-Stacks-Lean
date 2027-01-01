/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Estimates for the potential of a complete gradient shrinker

The arguments on the manifold are in the book. Here we check the cutoff
inequality, the square-root estimate along a curve, and the real-variable
bounds that convert the second variation estimate into growth of the potential.
-/

namespace RicciFlow.Geometry.ShrinkerGrowth

open Set Filter Topology

/-- The scalar inequality at a negative minimum of the cutoff times scalar curvature. -/
-- BEGIN READER cutoff_minimum
theorem cutoff_minimum {n L h R D G : ℝ} (hn : 0 < n) (hL : 0 < L)
    (hh : 0 < h) (hh' : h ≤ 1) (hr : R < 0)
    (hD : -(6 / L ^ 2) ≤ D) (hG : G ≤ 9 / L ^ 2)
    (hmin : 0 ≤ h ^ 2 * (R - 2 * R ^ 2 / n) + 2 * h * R * D - 6 * R * G) :
    -(33 * n / L ^ 2) ≤ h ^ 2 * R := by
  have hsign : h ^ 2 - 2 * (h ^ 2 * R) / n + 2 * h * D - 6 * G ≤ 0 := by
    apply nonpos_of_mul_nonneg_right _ hr
    convert hmin using 1
    ring
  have hd : -(6 / L ^ 2) ≤ h * D := by
    have ht : -(6 / L ^ 2) ≤ 0 := neg_nonpos.mpr (by positivity)
    have hz := mul_le_mul_of_nonpos_right hh' ht
    rw [one_mul] at hz
    exact hz.trans (mul_le_mul_of_nonneg_left hD hh.le)
  have hk : -(66 / L ^ 2) ≤ 2 * (h ^ 2 * R) / n := by
    simp only [div_eq_mul_inv] at hsign hd hG ⊢
    linarith [sq_nonneg h]
  have hz := (le_div_iff₀ hn).mp hk
  simp only [div_eq_mul_inv] at hz ⊢
  linarith
-- END READER cutoff_minimum

/-- Half-Lipschitz bound on the square root, including points where the potential vanishes. -/
-- BEGIN READER sqrt_along_curve
theorem sqrt_along_curve {f v : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hd : ∀ x ∈ Icc a b, HasDerivAt f (v x) x)
    (hf : ∀ x ∈ Icc a b, 0 ≤ f x)
    (hv : ∀ x ∈ Icc a b, |v x| ≤ Real.sqrt (f x)) :
    |Real.sqrt (f b) - Real.sqrt (f a)| ≤ (b - a) / 2 := by
  have he (ε : ℝ) (hε : 0 < ε) :
      |Real.sqrt (f b + ε) - Real.sqrt (f a + ε)| ≤ (b - a) / 2 := by
    have hp (x : ℝ) (hx : x ∈ Icc a b) : 0 < f x + ε := add_pos_of_nonneg_of_pos (hf x hx) hε
    have he' (x : ℝ) (hx : x ∈ Icc a b) :=
      (((hd x hx).add_const ε).sqrt (hp x hx).ne').hasDerivWithinAt
        (s := Icc a b)
    have hbound (x : ℝ) (hx : x ∈ Ico a b) :
        ‖v x / (2 * Real.sqrt (f x + ε))‖ ≤ (1 : ℝ) / 2 := by
      have hxx := Ico_subset_Icc_self hx
      have hpos := Real.sqrt_pos.mpr (hp x hxx)
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < 2 * Real.sqrt (f x + ε)),
        div_le_iff₀ (by positivity)]
      linarith [hv x hxx, Real.sqrt_le_sqrt (le_add_of_nonneg_right (a := f x) hε.le)]
    have hh := norm_image_sub_le_of_norm_deriv_le_segment' he' hbound b (right_mem_Icc.mpr hab)
    rw [Real.norm_eq_abs] at hh
    linarith
  have hc : Continuous (fun ε : ℝ => |Real.sqrt (f b + ε) - Real.sqrt (f a + ε)|) :=
    ((continuous_const.add continuous_id').sqrt.sub
      (continuous_const.add continuous_id').sqrt).abs
  have hlim := hc.continuousWithinAt (x := 0) (s := Ioi 0)
  simpa using le_of_tendsto (show Tendsto _ (𝓝[>] (0 : ℝ)) _ from hlim)
    (eventually_mem_nhdsWithin.mono fun ε hε => he ε hε)
-- END READER sqrt_along_curve

/-- Integrals on an endpoint interval of length one in the second variation argument. -/
-- BEGIN READER ramp_integrals
theorem ramp_integrals :
    (∫ u in (0 : ℝ)..1, u ^ 2) = 1 / 3 ∧ (∫ u in (0 : ℝ)..1, 2 * u) = 1 := by
  constructor
  · have h (x : ℝ) : HasDerivAt (fun y => y ^ 3 / 3) (x ^ 2) x := by
      convert ((hasDerivAt_id' x).fun_pow 3).div_const 3 using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => h u)
      ((continuous_id'.pow 2).intervalIntegrable _ _)]
    norm_num
  · have h (x : ℝ) : HasDerivAt (fun y => y ^ 2) (2 * x) x := by
      convert (hasDerivAt_id' x).fun_pow 2 using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => h u)
      ((continuous_const.mul continuous_id').intervalIntegrable _ _)]
    norm_num
-- END READER ramp_integrals

/-- Combine the soliton equation, the index bound and the two endpoint estimates. -/
-- BEGIN READER endpoint_estimate
theorem endpoint_estimate {n r x y I H : ℝ}
    (hsol : I + H = (r - 2 + 2 / 3) / 2) (hindex : I ≤ 2 * (n - 1))
    (hend : H ≤ (x + 1 / 2) + (y + 1 / 2)) :
    r / 2 ≤ x + y + 2 * n - 1 / 3 := by
  linarith
-- END READER endpoint_estimate

/-- Growth in terms of distance from a minimum. Inputs are square roots of the potential. -/
-- BEGIN READER growth_bounds
theorem growth_bounds {n r p x : ℝ} (hn : 1 ≤ n) (hx : 0 ≤ x)
    (hp : p ^ 2 ≤ n / 2) (hu : x ≤ p + r / 2)
    (hl : r / 2 ≤ p + x + 2 * n - 1 / 3) :
    (max (r - 5 * n) 0) ^ 2 / 4 ≤ x ^ 2 ∧
      x ^ 2 ≤ (r + Real.sqrt (2 * n)) ^ 2 / 4 := by
  have hp' : 2 * p ≤ Real.sqrt (2 * n) := by
    nlinarith [Real.sq_sqrt (by linarith : 0 ≤ 2 * n), Real.sqrt_nonneg (2 * n)]
  have hroot : Real.sqrt (2 * n) ≤ n + 1 / 2 := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · linarith
    · nlinarith [sq_nonneg (n - 1 / 2)]
  have he : max (r - 5 * n) 0 ≤ 2 * x := max_le (by linarith) (by linarith)
  have ht : 2 * x ≤ r + Real.sqrt (2 * n) := by linarith
  constructor
  · nlinarith [pow_le_pow_left₀ (le_max_right (r - 5 * n) 0) he 2]
  · nlinarith [pow_le_pow_left₀ (by linarith : 0 ≤ 2 * x) ht 2]
-- END READER growth_bounds

end RicciFlow.Geometry.ShrinkerGrowth
