/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.Integral.SecondMoment
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.NormNum
/-! # Square-root moments and finite real integral differences -/
open Filter
open scoped ENNReal
namespace MeasureTheory

/-- On a probability space, the mean square root is bounded by the square root of the mean.
The nonnegative random variable may have infinite integral. -/
theorem lintegral_rpow_half_le_rpow_half_lintegral {A : Type*} [MeasurableSpace A]
    (μ : Measure A) [IsProbabilityMeasure μ] {f : A → ℝ≥0∞} (hf : AEMeasurable f μ) :
    (∫⁻ x, f x ^ (1 / (2 : ℝ)) ∂μ) ≤ (∫⁻ x, f x ∂μ) ^ (1 / (2 : ℝ)) := by
  have h := lintegral_le_lintegral_sq_rpow_half μ (hf.pow_const (1 / (2 : ℝ)))
  have hs (a : ℝ≥0∞) : (a ^ (1 / (2 : ℝ))) ^ 2 = a := by
    rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]
    norm_num
  simpa only [hs] using h
/-- Integrate a nonnegative real difference of two finite extended integrals.
The finiteness hypotheses ensure the real subtraction represents actual integrals. -/
theorem lintegral_ofReal_sub_toReal_add_const {A : Type*} [MeasurableSpace A]
    (μ : Measure A) [IsProbabilityMeasure μ] {f g : A → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g)
    (hfi : (∫⁻ x, f x ∂μ) ≠ ∞) (hgi : (∫⁻ x, g x ∂μ) ≠ ∞) (C : ℝ)
    (hn : ∀ᵐ x ∂μ, 0 ≤ (f x).toReal - (g x).toReal + C) :
    (∫⁻ x, ENNReal.ofReal ((f x).toReal - (g x).toReal + C) ∂μ) =
      ENNReal.ofReal ((∫⁻ x, f x ∂μ).toReal - (∫⁻ x, g x ∂μ).toReal + C) := by
  have hF := integrable_toReal_of_lintegral_ne_top hf.aemeasurable hfi
  have hG := integrable_toReal_of_lintegral_ne_top hg.aemeasurable hgi
  rw [← ofReal_integral_eq_lintegral_ofReal
    (f := fun x => (f x).toReal - (g x).toReal + C)
    ((hF.sub hG).add (integrable_const C)) hn,
    integral_add (f := fun x => (f x).toReal - (g x).toReal)
      (hF.sub hG) (integrable_const C), integral_sub hF hG,
    integral_toReal hf.aemeasurable (ae_lt_top hf hfi),
    integral_toReal hg.aemeasurable (ae_lt_top hg hgi)]
  simp

end MeasureTheory
