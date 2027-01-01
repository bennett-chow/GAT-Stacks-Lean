/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

/-! Passing from a square-mean error to its absolute-mean error. -/
noncomputable section
open MeasureTheory Set
namespace MeasureTheory
/-- On a finite measure space of positive mass, the square-mean error bound
implies the absolute-mean bound with the same tolerance. -/
theorem integral_abs_le_mul_measureReal_of_integral_sq_le
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (f : X → ℝ) (hf : Integrable f μ) (hf2 : Integrable (fun x => f x ^ 2) μ)
    (hm : 0 < μ.real univ) {δ : ℝ} (hδ : 0 ≤ δ)
    (h2 : (∫ x, f x ^ 2 ∂μ) ≤ δ ^ 2 * μ.real univ) :
    (∫ x, |f x| ∂μ) ≤ δ * μ.real univ := by
  let m := μ.real univ
  let a := ∫ x, |f x| ∂μ
  let c := a / m
  have hnon : 0 ≤ ∫ x, (f x ^ 2 - (2 * c) * |f x| + c ^ 2) ∂μ := by
    apply integral_nonneg
    intro x
    change 0 ≤ f x ^ 2 - (2 * c) * |f x| + c ^ 2
    nlinarith [sq_nonneg (|f x| - c), sq_abs (f x)]
  have hp : Integrable (fun x => f x ^ 2 - (2 * c) * |f x|) μ :=
    hf2.sub (hf.abs.const_mul (2 * c))
  have hc2 : Integrable (fun _ : X => c ^ 2) μ := integrable_const _
  have hca : Integrable (fun x => (2 * c) * |f x|) μ := hf.abs.const_mul (2 * c)
  rw [integral_add hp hc2, integral_sub hf2 hca, integral_const_mul, integral_const] at hnon
  have hm0 : m ≠ 0 := ne_of_gt hm
  have hcm : c * m = a := div_mul_cancel₀ a hm0
  have ha0 : 0 ≤ a := integral_nonneg (fun _ => abs_nonneg _)
  have hs : a ^ 2 ≤ m * (∫ x, f x ^ 2 ∂μ) := by
    have hh := mul_nonneg (le_of_lt hm) hnon
    change 0 ≤ m * ((∫ x, f x ^ 2 ∂μ) - 2 * c * a + m * c ^ 2) at hh
    nlinarith [sq_nonneg (c * m - a)]
  have hs2 := mul_le_mul_of_nonneg_left h2 (le_of_lt hm)
  change a ≤ δ * m
  nlinarith [mul_nonneg hδ (le_of_lt hm)]
end MeasureTheory
