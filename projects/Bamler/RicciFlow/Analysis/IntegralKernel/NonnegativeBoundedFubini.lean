/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow, Peng Lu (Codex-assisted)
-/
import Mathlib.MeasureTheory.Integral.Prod

/-! # Fubini for a bounded nonnegative kernel action -/
set_option autoImplicit false
noncomputable section
open Filter MeasureTheory
namespace RicciFlow.Analysis.IntegralKernel
variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]

omit [SFinite μ] in
/-- A finite outer kernel mass and bounded nonnegative inner kernel action
prove product integrability before exchanging the actual integrals. -/
theorem nonnegative_bounded_kernel_integrable
    (k : α → ℝ) (q : α → β → ℝ) (f : β → ℝ) {A : ℝ}
    (hk : Integrable k μ) (hkpos : ∀ x, 0 ≤ k x)
    (hqf : ∀ x, Integrable (fun y => q x y * f y) ν)
    (hqfpos : ∀ x y, 0 ≤ q x y * f y)
    (hA : ∀ x, (∫ y, q x y * f y ∂ν) ≤ A)
    (hm : AEStronglyMeasurable (fun z : α × β => k z.1 * (q z.1 z.2 * f z.2)) (μ.prod ν)) :
    Integrable (fun z : α × β => k z.1 * (q z.1 z.2 * f z.2)) (μ.prod ν) := by
  apply (integrable_prod_iff hm).mpr
  refine ⟨Eventually.of_forall (fun x => (hqf x).const_mul (k x)), ?_⟩
  apply (hk.const_mul A).mono' hm.norm.integral_prod_right'
  filter_upwards with x
  have he : (∫ y, ‖k x * (q x y * f y)‖ ∂ν) = k x * ∫ y, q x y * f y ∂ν := by
    simp_rw [Real.norm_of_nonneg (mul_nonneg (hkpos x) (hqfpos x _))]
    exact integral_const_mul _ _
  rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _)), he]
  simpa only [mul_comm A] using mul_le_mul_of_nonneg_left (hA x) (hkpos x)

/-- Exact kernel composition against a nonnegative datum, after genuine
product integrability has been established. -/
theorem integral_nonnegative_bounded_kernel_action
    (k : α → ℝ) (q : α → β → ℝ) (f : β → ℝ) {A : ℝ}
    (hk : Integrable k μ) (hkpos : ∀ x, 0 ≤ k x)
    (hqf : ∀ x, Integrable (fun y => q x y * f y) ν)
    (hqfpos : ∀ x y, 0 ≤ q x y * f y)
    (hA : ∀ x, (∫ y, q x y * f y ∂ν) ≤ A)
    (hm : AEStronglyMeasurable (fun z : α × β => k z.1 * (q z.1 z.2 * f z.2)) (μ.prod ν)) :
    (∫ x, k x * (∫ y, q x y * f y ∂ν) ∂μ) =
      ∫ y, (∫ x, k x * q x y ∂μ) * f y ∂ν := by
  have hi := nonnegative_bounded_kernel_integrable k q f hk hkpos hqf hqfpos hA hm
  calc
    _ = ∫ x, ∫ y, k x * (q x y * f y) ∂ν ∂μ := by simp only [integral_const_mul]
    _ = ∫ y, ∫ x, k x * (q x y * f y) ∂μ ∂ν := integral_integral_swap hi
    _ = _ := by simp only [← mul_assoc, integral_mul_const]

end RicciFlow.Analysis.IntegralKernel
