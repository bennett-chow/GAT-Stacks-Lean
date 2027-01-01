/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable

/-!
# Monotone variation controls the integral of the derivative

The inequality retains jumps and singular variation. Absolute continuity and
continuity at the endpoints are not hypotheses. The derivative is the ordinary
totalized derivative of the same function used by the consumer.
-/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace RicciFlow.Analysis

/-- The ordinary derivative of a monotone real function is integrable and
nonnegative almost everywhere; its integral is bounded by the total increase. -/
theorem monotoneOn_integrable_deriv_bounds {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : MonotoneOn f (Icc a b)) :
    IntervalIntegrable (deriv f) volume a b ∧
      (∀ᵐ x ∂volume.restrict (Icc a b), 0 ≤ deriv f x) ∧
      0 ≤ (∫ x in a..b, deriv f x) ∧ (∫ x in a..b, deriv f x) ≤ f b - f a := by
  have hfu : MonotoneOn f (uIcc a b) := by simpa only [uIcc_of_le hab] using hf
  have habf : 0 ≤ f b - f a := sub_nonneg.mpr (hf ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab)
  refine ⟨hfu.intervalIntegrable_deriv, ?_, ?_⟩
  · rw [← restrict_Ioo_eq_restrict_Icc, ae_restrict_iff' measurableSet_Ioo]
    exact ae_of_all _ fun x hx => by
      rw [← derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)]
      exact hf.derivWithin_nonneg
  · simpa only [uIcc_of_le habf, mem_Icc] using hfu.intervalIntegral_deriv_mem_uIcc

/-- Negating an antitone function gives an integrable nonnegative decrease density.
Its integral can be strictly smaller than the total drop. -/
theorem antitoneOn_integrable_neg_deriv_bounds {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : AntitoneOn f (Icc a b)) :
    IntervalIntegrable (fun x => -deriv f x) volume a b ∧
      (∀ᵐ x ∂volume.restrict (Icc a b), 0 ≤ -deriv f x) ∧
      0 ≤ (∫ x in a..b, -deriv f x) ∧ (∫ x in a..b, -deriv f x) ≤ f a - f b := by
  have hneg : MonotoneOn (-f) (Icc a b) := hf.neg
  simpa only [deriv.neg', Pi.neg_apply, neg_sub_neg] using
    monotoneOn_integrable_deriv_bounds hab hneg

/-- An almost-everywhere lower bound for the decrease density controls total
variation, without excluding jumps or singular variation. -/
theorem antitoneOn_decrease_of_ae_neg_deriv_lower_bound {f : ℝ → ℝ} {a b c : ℝ}
    (hab : a ≤ b) (hf : AntitoneOn f (Icc a b))
    (hderiv : ∀ᵐ x ∂volume.restrict (Ioo a b), c ≤ -deriv f x) :
    c * (b - a) ≤ f a - f b := by
  obtain ⟨hi, _, _, hupper⟩ := antitoneOn_integrable_neg_deriv_bounds hab hf
  have hderiv' : ∀ᵐ x ∂volume.restrict (Icc a b), c ≤ -deriv f x := by
    simpa only [restrict_Ioo_eq_restrict_Icc] using hderiv
  have h := intervalIntegral.integral_mono_ae_restrict hab
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => c) volume a b) hi hderiv'
  have hconst : (∫ _ : ℝ in a..b, c) = c * (b - a) := by
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  exact (hconst ▸ h).trans hupper

end RicciFlow.Analysis
