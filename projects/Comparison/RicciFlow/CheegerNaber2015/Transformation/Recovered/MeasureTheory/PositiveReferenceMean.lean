/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Tactic

/-! An actual probability mean close to one gives a controlled positive inverse. -/
noncomputable section
namespace MeasureTheory
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- A genuine first-moment error strictly below one makes the actual reference
mean positive and bounds both its inverse and the inverse's distance from one. -/
theorem positive_inverse_integral_bounds_of_unit_error
    {f : X → ℝ} (hf : Integrable f μ) {δ : ℝ} (hδ : δ < 1)
    (herr : (∫ x, |f x - 1| ∂μ) ≤ δ) :
    let c := ∫ x, f x ∂μ
    0 < c ∧ 0 < c⁻¹ ∧ c⁻¹ ≤ (1 - δ)⁻¹ ∧ |c⁻¹ - 1| ≤ δ / (1 - δ) := by
  let c := ∫ x, f x ∂μ
  have hab : |c - 1| ≤ δ := by
    have hh := (abs_integral_le_integral_abs (f := fun x => f x - 1) (μ := μ)).trans herr
    simpa only [integral_sub hf (integrable_const 1), integral_const, probReal_univ,
      smul_eq_mul, one_mul, c] using hh
  have hd : 0 < 1 - δ := by linarith
  have hlo : 1 - δ ≤ c := by linarith [(abs_le.mp hab).1]
  have hc : 0 < c := hd.trans_le hlo
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans hab
  have hi : c⁻¹ ≤ (1 - δ)⁻¹ := (inv_le_inv₀ hc hd).mpr hlo
  refine ⟨hc, inv_pos.mpr hc, hi, ?_⟩
  have he : c⁻¹ - 1 = -(c - 1) / c := by
    apply (eq_div_iff hc.ne').mpr
    rw [sub_mul, inv_mul_cancel₀ hc.ne', one_mul]
    ring
  rw [he, abs_div, abs_neg, abs_of_pos hc]
  exact (div_le_div_of_nonneg_right hab hc.le).trans
    (div_le_div_of_nonneg_left hδ0 hd hlo)
end MeasureTheory
