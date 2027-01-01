/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.Integral.SecondMoment

/-!
# First-moment tails controlled by a second moment

These extended-integral estimates require no finiteness assumption on the
measure or second moment. They are useful for transport approximation and
uniform first-moment integrability.
-/

open scoped ENNReal

namespace MeasureTheory

/-- A second moment controls a scaled first-moment tail. -/
theorem mul_setLIntegral_le_lintegral_sq
    {α : Type*} [MeasurableSpace α] (μ : Measure α) {f : α → ℝ≥0∞}
    (hf : Measurable f) (r : ℝ≥0∞) :
    r * (∫⁻ x in {x | r ≤ f x}, f x ∂μ) ≤ ∫⁻ x, f x ^ 2 ∂μ := by
  rw [← lintegral_const_mul r hf]
  calc
    (∫⁻ x in {x | r ≤ f x}, r * f x ∂μ) ≤ ∫⁻ x in {x | r ≤ f x}, f x ^ 2 ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (measurableSet_le measurable_const hf)] with x hx
      simpa only [pow_two] using mul_le_mul hx (le_rfl : f x ≤ f x) bot_le bot_le
    _ ≤ _ := lintegral_mono' Measure.restrict_le_self le_rfl

/-- A positive finite threshold gives the usual inverse-radius tail bound. -/
theorem setLIntegral_le_lintegral_sq_div
    {α : Type*} [MeasurableSpace α] (μ : Measure α) {f : α → ℝ≥0∞}
    (hf : Measurable f) {r : ℝ≥0∞} (hr : r ≠ 0) (hrtop : r ≠ ∞) :
    (∫⁻ x in {x | r ≤ f x}, f x ∂μ) ≤ (∫⁻ x, f x ^ 2 ∂μ) / r := by
  apply (ENNReal.le_div_iff_mul_le (Or.inl hr) (Or.inl hrtop)).mpr
  simpa only [mul_comm] using mul_setLIntegral_le_lintegral_sq μ hf r

/-- Holder bounds the first moment on any set by the global second moment
and the square root of the set's mass. -/
theorem setLIntegral_le_lintegral_sq_rpow_half_mul
    {α : Type*} [MeasurableSpace α] (μ : Measure α) {f : α → ℝ≥0∞}
    (hf : Measurable f) (s : Set α) :
    (∫⁻ x in s, f x ∂μ) ≤ (∫⁻ x, f x ^ 2 ∂μ) ^ (1 / (2 : ℝ)) *
      (μ s) ^ (1 / (2 : ℝ)) := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ.restrict s) Real.HolderConjugate.two_two
    hf.aemeasurable (aemeasurable_const : AEMeasurable (fun _ : α => (1 : ℝ≥0∞)) (μ.restrict s))
  simp only [Pi.mul_apply, mul_one, one_pow, lintegral_const, one_mul, Measure.restrict_apply_univ,
    ENNReal.rpow_two] at h
  refine h.trans ?_
  refine mul_le_mul ?_ le_rfl bot_le bot_le
  exact ENNReal.rpow_le_rpow (lintegral_mono' Measure.restrict_le_self le_rfl) (by norm_num)

end MeasureTheory
