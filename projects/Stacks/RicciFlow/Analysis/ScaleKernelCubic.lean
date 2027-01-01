/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import RicciFlow.Analysis.ScaleKernel

/-! # The cubic scale kernel

The second kernel of the scale integral is

`K₃(y) = ∫_4^∞ e^{-y/T} T⁻³ dT`.

This file proves that it is integrable for every `y ≥ 0` and decays like `(1+y)⁻²`, with
`K₃(y) ≤ 5/(1+y)²` (`scale_kernel_cubic`).

The proof splits the exponential into two equal factors. Since `e^s ≥ 1 + s`, for `T ≥ 4`
one has `e^{-y/(2T)}/T ≤ 2/(2T + y) ≤ 2/(2 + y)`. The remaining factor `e^{-(y/2)/T}/T²` is
the integrand of the first kernel `K` at `y/2`, so
`K₃(y) ≤ 2/(2+y) · K(y/2) ≤ 2/(2+y) · 5/(2(2+y)) = 5/(2+y)² ≤ 5/(1+y)²`
by `scale_kernel_bounds`. The constant `5` is not optimized.
-/

namespace RicciFlow.Analysis

open MeasureTheory Set Real

/-- For `T ≥ 4` and `y ≥ 0` the cubic integrand is nonnegative and bounded by
`2/(2+y)` times the first kernel integrand at `y/2`. -/
private lemma cubic_integrand_le {y T : ℝ} (hy : 0 ≤ y) (hT : 4 ≤ T) :
    0 ≤ Real.exp (-(y / T)) / T ^ 3 ∧
    Real.exp (-(y / T)) / T ^ 3 ≤ 2 / (2 + y) * (Real.exp (-(y / 2 / T)) / T ^ 2) := by
  have hT0 : 0 < T := by linarith
  refine ⟨by positivity, ?_⟩
  set a := Real.exp (-(y / 2 / T)) with ha
  have ha0 : 0 < a := Real.exp_pos _
  have hsplit : Real.exp (-(y / T)) = a * a := by
    rw [ha, ← Real.exp_add]; congr 1; field_simp; ring
  -- `e^{s} ≥ 1 + s` at `s = y/(2T)` gives `a (2T + y) ≤ 2T`.
  have hkey : a * (2 * T + y) ≤ 2 * T := by
    have h := Real.add_one_le_exp (y / 2 / T)
    have hmul : a * Real.exp (y / 2 / T) = 1 := by
      rw [ha, ← Real.exp_add]; simp
    have h1 : a * (y / 2 / T + 1) ≤ 1 := by nlinarith
    have h2 : a * (y / 2 / T + 1) * (2 * T) = a * (2 * T + y) := by field_simp; ring
    nlinarith
  have hkey' : a * (2 + y) ≤ 2 * T := by nlinarith
  rw [hsplit, div_le_iff₀ (by positivity)]
  have : 2 / (2 + y) * (a / T ^ 2) * T ^ 3 = 2 * a * T / (2 + y) := by
    field_simp
  rw [this, le_div_iff₀ (by positivity)]
  nlinarith

/-- The cubic scale kernel: for `y ≥ 0`, `T ↦ e^{-y/T} T⁻³` is integrable on `(4, ∞)` and
`∫_4^∞ e^{-y/T} T⁻³ dT ≤ 5/(1+y)²`. -/
theorem scale_kernel_cubic {y : ℝ} (hy : 0 ≤ y) :
    IntegrableOn (fun T : ℝ => Real.exp (-(y / T)) / T ^ 3) (Ioi 4) ∧
    ∫ T in Ioi (4 : ℝ), Real.exp (-(y / T)) / T ^ 3 ≤ 5 / (1 + y) ^ 2 := by
  have hy2 : 0 ≤ y / 2 := by positivity
  have hdom : IntegrableOn
      (fun T : ℝ => 2 / (2 + y) * (Real.exp (-(y / 2 / T)) / T ^ 2)) (Ioi 4) :=
    (scale_kernel_integrableOn hy2).const_mul _
  have hmeas : AEStronglyMeasurable (fun T : ℝ => Real.exp (-(y / T)) / T ^ 3)
      (volume.restrict (Ioi 4)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    intro T hT
    have hT0 : T ≠ 0 := by have : (4 : ℝ) < T := hT; positivity
    have hT3 : T ^ 3 ≠ 0 := pow_ne_zero 3 hT0
    have hc : ContinuousAt (fun T : ℝ => Real.exp (-(y / T)) / T ^ 3) T := by
      fun_prop (disch := first | assumption | simpa using hT3)
    exact hc.continuousWithinAt
  have hint : IntegrableOn (fun T : ℝ => Real.exp (-(y / T)) / T ^ 3) (Ioi 4) := by
    refine hdom.mono' hmeas ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun T hT => ?_
    have h := cubic_integrand_le hy (le_of_lt hT)
    rw [Real.norm_of_nonneg h.1]
    exact h.2
  refine ⟨hint, ?_⟩
  calc ∫ T in Ioi (4 : ℝ), Real.exp (-(y / T)) / T ^ 3
      ≤ ∫ T in Ioi (4 : ℝ), 2 / (2 + y) * (Real.exp (-(y / 2 / T)) / T ^ 2) :=
        setIntegral_mono_on hint hdom measurableSet_Ioi
          fun T hT => (cubic_integrand_le hy (le_of_lt hT)).2
    _ = 2 / (2 + y) * ∫ T in Ioi (4 : ℝ), Real.exp (-(y / 2 / T)) / T ^ 2 :=
        integral_const_mul _ _
    _ ≤ 2 / (2 + y) * (5 / (4 * (1 + y / 2))) := by
        gcongr
        exact (scale_kernel_bounds hy2).2
    _ ≤ 5 / (1 + y) ^ 2 := by
        rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith

end RicciFlow.Analysis
