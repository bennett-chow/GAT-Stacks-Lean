/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Exp

/-! # The scale kernel

Integrating a Gaussian quantity `Z_H(T) = ∫ H e^{-f/T}` against `dT/T²` over `T ≥ 4`
produces, by Tonelli, the weighted integral of `H` against the kernel

`K(y) = ∫_4^∞ e^{-y/T} T⁻² dT`, evaluated at `y = f`.

This file computes the kernel. For `y > 0` the function `T ↦ e^{-y/T}/y` is an
antiderivative, which increases to `1/y`, so `K(y) = (1 - e^{-y/4})/y`. For `y = 0` the
kernel is `∫_4^∞ T⁻² dT = 1/4` (`scale_kernel_zero`); the positive-`y` formula is
restricted to `y > 0` because its quotient evaluates to `0` at `y = 0` in Lean.

For nonnegative measurable `H` and `f` on a σ-finite measure space, Tonelli gives
`∫_4^∞ Z_H(T) dT/T² = ∫ H K(f) dμ`, with both sides understood as nonnegative integrals.
Since `K(f)` lies between `1/[4(1+f)]` and `5/[4(1+f)]` (`scale_kernel_bounds`), this
scale integral is finite exactly when `∫ H/(1+f) dμ` is finite. This file proves the
kernel identity and estimates used in that argument; the Tonelli step is not here.
-/

namespace RicciFlow.Analysis

open MeasureTheory Set Filter Real
open scoped Topology

/-- The derivative of the antiderivative `T ↦ e^{-y/T}/y` is the kernel integrand. -/
private lemma hasDerivAt_kernel_primitive {y T : ℝ} (hy : y ≠ 0) (hT : T ≠ 0) :
    HasDerivAt (fun T : ℝ => Real.exp (-(y / T)) / y) (Real.exp (-(y / T)) / T ^ 2) T := by
  have h1 : HasDerivAt (fun T : ℝ => -(y / T)) (y / T ^ 2) T := by
    have := ((hasDerivAt_inv hT).const_mul y).neg
    convert this using 1
    · ext T; simp [div_eq_mul_inv]
    · ring
  have h2 := (h1.exp).div_const y
  convert h2 using 1
  field_simp

/-- The zero endpoint: for `y = 0` the integrand is integrable on `(4, ∞)` and the kernel
is `∫_4^∞ T⁻² dT = 1/4`. -/
theorem scale_kernel_zero :
    IntegrableOn (fun T : ℝ => Real.exp (-((0 : ℝ) / T)) / T ^ 2) (Ioi 4) ∧
    ∫ T in Ioi (4 : ℝ), Real.exp (-((0 : ℝ) / T)) / T ^ 2 = 1 / 4 := by
  have hderiv : ∀ x ∈ Ici (4 : ℝ), HasDerivAt (fun T : ℝ => -T⁻¹)
      (Real.exp (-((0 : ℝ) / x)) / x ^ 2) x := by
    intro x hx
    have hx0 : x ≠ 0 := by have : (4 : ℝ) ≤ x := hx; positivity
    convert (hasDerivAt_inv hx0).neg using 1
    simp [div_eq_mul_inv]
  have hpos : ∀ x ∈ Ioi (4 : ℝ), 0 ≤ Real.exp (-((0 : ℝ) / x)) / x ^ 2 :=
    fun x _ => by positivity
  have hlim : Tendsto (fun T : ℝ => -T⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).neg
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hderiv hpos hlim, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hpos hlim]
  norm_num

/-- The scale kernel: `∫_4^∞ e^{-y/T} T⁻² dT = (1 - e^{-y/4})/y` for `y > 0`, and the
integrand is integrable. -/
theorem scale_kernel_integral {y : ℝ} (hy : 0 < y) :
    IntegrableOn (fun T : ℝ => Real.exp (-(y / T)) / T ^ 2) (Ioi 4) ∧
    ∫ T in Ioi (4 : ℝ), Real.exp (-(y / T)) / T ^ 2 = (1 - Real.exp (-(y / 4))) / y := by
  have hderiv : ∀ x ∈ Ici (4 : ℝ), HasDerivAt (fun T : ℝ => Real.exp (-(y / T)) / y)
      (Real.exp (-(y / x)) / x ^ 2) x := by
    intro x hx
    have hx0 : x ≠ 0 := by have : (4 : ℝ) ≤ x := hx; positivity
    exact hasDerivAt_kernel_primitive hy.ne' hx0
  have hpos : ∀ x ∈ Ioi (4 : ℝ), 0 ≤ Real.exp (-(y / x)) / x ^ 2 :=
    fun x _ => by positivity
  have hlim : Tendsto (fun T : ℝ => Real.exp (-(y / T)) / y) atTop (𝓝 (1 / y)) := by
    have h0 : Tendsto (fun T : ℝ => -(y / T)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.div_atTop tendsto_id :
        Tendsto (fun T : ℝ => y / T) atTop (𝓝 0)).neg
    have := ((Real.continuous_exp.tendsto 0).comp h0).div_const y
    simpa using this
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hderiv hpos hlim, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hpos hlim]
  field_simp

/-- The kernel integrand is integrable on `(4, ∞)` for every `y ≥ 0`. -/
theorem scale_kernel_integrableOn {y : ℝ} (hy : 0 ≤ y) :
    IntegrableOn (fun T : ℝ => Real.exp (-(y / T)) / T ^ 2) (Ioi 4) := by
  rcases hy.eq_or_lt with rfl | hy
  · exact scale_kernel_zero.1
  · exact (scale_kernel_integral hy).1

/-- The scale kernel is comparable to `1/(1+y)`: for `y ≥ 0`,
`1/(4(1+y)) ≤ ∫_4^∞ e^{-y/T} T⁻² dT ≤ 5/(4(1+y))`. -/
theorem scale_kernel_bounds {y : ℝ} (hy : 0 ≤ y) :
    1 / (4 * (1 + y)) ≤ ∫ T in Ioi (4 : ℝ), Real.exp (-(y / T)) / T ^ 2 ∧
    ∫ T in Ioi (4 : ℝ), Real.exp (-(y / T)) / T ^ 2 ≤ 5 / (4 * (1 + y)) := by
  rcases hy.eq_or_lt with rfl | hy
  · rw [scale_kernel_zero.2]
    constructor <;> norm_num
  rw [(scale_kernel_integral hy).2]
  set e := Real.exp (-(y / 4)) with he
  have he0 : 0 < e := Real.exp_pos _
  have he1 : e ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [div_pos hy (by norm_num : (0:ℝ) < 4)])
  -- `e^{y/4} ≥ 1 + y/4`, i.e. `e (1 + y/4) ≤ 1`.
  have hlow : e * (1 + y / 4) ≤ 1 := by
    have h := Real.add_one_le_exp (y / 4)
    have hmul : e * Real.exp (y / 4) = 1 := by
      rw [he, ← Real.exp_add]; simp
    nlinarith
  -- `1 - e^{-y/4} ≤ y/4`.
  have hup : 1 - e ≤ y / 4 := by
    have h := Real.add_one_le_exp (-(y / 4))
    rw [← he] at h; linarith
  constructor
  · rw [div_le_div_iff₀ (by positivity) hy]
    nlinarith
  · rw [div_le_div_iff₀ hy (by positivity)]
    nlinarith

end RicciFlow.Analysis
