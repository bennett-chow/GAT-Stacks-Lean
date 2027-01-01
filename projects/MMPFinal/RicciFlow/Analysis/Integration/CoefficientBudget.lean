/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.CutoffError

/-!
# Integrable coefficient errors and probability L2 control

Bounded measurable coefficients multiply integrable errors without losing
integrability. Absolute-integral bounds and a probability-space L2 estimate
supply quantitative control of transport defects.
-/

noncomputable section
namespace MeasureTheory
/-- A bounded measurable coefficient preserves an integrable error and bounds its L1 cost. -/
theorem integrable_mul_and_integral_abs_le_of_bounded
    {S : Type*} [MeasurableSpace S] {μ : Measure S} {c e : S → ℝ}
    (hc : AEStronglyMeasurable c μ) (he : Integrable e μ)
    {C : ℝ} (hC : ∀ᵐ x ∂μ, |c x| ≤ C) :
    Integrable (fun x => c x * e x) μ ∧
      (∫ x, |c x * e x| ∂μ) ≤ C * (∫ x, |e x| ∂μ) := by
  have hi := he.bdd_mul hc (by simpa only [Real.norm_eq_abs] using hC)
  refine ⟨hi, ?_⟩
  have hb : Integrable (fun x => C * |e x|) μ := by
    simpa only [Real.norm_eq_abs] using he.norm.const_mul C
  calc
    _ ≤ ∫ x, C * |e x| ∂μ := by
      apply integral_mono_ae hi.norm hb
      filter_upwards [hC] with x hx
      change |c x * e x| ≤ C * |e x|
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
    _ = _ := integral_const_mul _ _

/-- Three bounded coefficient errors have a genuine integrable total and the stated L1 bound. -/
theorem integrable_three_terms_and_integral_abs_le
    {S : Type*} [MeasurableSpace S] {μ : Measure S}
    {c₁ c₂ c₃ e₁ e₂ e₃ : S → ℝ}
    (hc₁ : AEStronglyMeasurable c₁ μ) (hc₂ : AEStronglyMeasurable c₂ μ)
    (hc₃ : AEStronglyMeasurable c₃ μ)
    (he₁ : Integrable e₁ μ) (he₂ : Integrable e₂ μ) (he₃ : Integrable e₃ μ)
    {C : ℝ} (h₁ : ∀ᵐ x ∂μ, |c₁ x| ≤ C) (h₂ : ∀ᵐ x ∂μ, |c₂ x| ≤ C)
    (h₃ : ∀ᵐ x ∂μ, |c₃ x| ≤ C) :
    Integrable (fun x => c₁ x * e₁ x + c₂ x * e₂ x + c₃ x * e₃ x) μ ∧
    (∫ x, |c₁ x * e₁ x + c₂ x * e₂ x + c₃ x * e₃ x| ∂μ) ≤
      C * ((∫ x, |e₁ x| ∂μ) + (∫ x, |e₂ x| ∂μ) + (∫ x, |e₃ x| ∂μ)) := by
  obtain ⟨hi₁,hb₁⟩ := integrable_mul_and_integral_abs_le_of_bounded hc₁ he₁ h₁
  obtain ⟨hi₂,hb₂⟩ := integrable_mul_and_integral_abs_le_of_bounded hc₂ he₂ h₂
  obtain ⟨hi₃,hb₃⟩ := integrable_mul_and_integral_abs_le_of_bounded hc₃ he₃ h₃
  have hi := (hi₁.add hi₂).add hi₃
  refine ⟨hi, ?_⟩
  have hab₁ : Integrable (fun x => |c₁ x * e₁ x|) μ := by
    simpa only [Real.norm_eq_abs] using hi₁.norm
  have hab₂ : Integrable (fun x => |c₂ x * e₂ x|) μ := by
    simpa only [Real.norm_eq_abs] using hi₂.norm
  have hab₃ : Integrable (fun x => |c₃ x * e₃ x|) μ := by
    simpa only [Real.norm_eq_abs] using hi₃.norm
  have hab₁₂ : Integrable (fun x => |c₁ x * e₁ x| + |c₂ x * e₂ x|) μ :=
    hab₁.add hab₂
  calc
    _ ≤ ∫ x, |c₁ x * e₁ x| + |c₂ x * e₂ x| + |c₃ x * e₃ x| ∂μ := by
      apply integral_mono_ae hi.norm ((hab₁.add hab₂).add hab₃)
      exact Filter.Eventually.of_forall fun x => by
        change |c₁ x * e₁ x + c₂ x * e₂ x + c₃ x * e₃ x| ≤ _
        exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ = (∫ x, |c₁ x * e₁ x| ∂μ) + (∫ x, |c₂ x * e₂ x| ∂μ) +
        (∫ x, |c₃ x * e₃ x| ∂μ) := by
      rw [integral_add hab₁₂ hab₃, integral_add hab₁ hab₂]
    _ ≤ _ := by nlinarith
end MeasureTheory

noncomputable section
open MeasureTheory
namespace MeasureTheory
/-- On a probability space the L1 norm is at most the actual L2 norm. -/
theorem integral_abs_le_sqrt_integral_sq
    {S : Type*} [MeasurableSpace S] {μ : Measure S} [IsProbabilityMeasure μ]
    {f : S → ℝ} (hf : MemLp f 2 μ) :
    (∫ x, |f x| ∂μ) ≤ Real.sqrt (∫ x, f x ^ 2 ∂μ) := by
  have h := integral_abs_le_sqrt_energy_of_sq_le hf.aestronglyMeasurable hf.integrable_sq
    (show (0 : ℝ) ≤ 1 by norm_num)
    (Filter.Eventually.of_forall fun x => (show f x ^ 2 ≤ 1 ^ 2 * f x ^ 2 by simp))
  simpa only [one_mul] using h.2
end MeasureTheory

