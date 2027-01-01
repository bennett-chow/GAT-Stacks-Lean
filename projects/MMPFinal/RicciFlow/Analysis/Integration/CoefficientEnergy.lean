/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.CoefficientBudget

/-!
# Squared integral of three bounded-coefficient errors

Three measurable bounded coefficients multiply L2 errors with a
quantitative squared-integral bound, for an arbitrary measure.
-/

noncomputable section
open MeasureTheory
namespace MeasureTheory
/-- Three bounded coefficient errors have finite squared integral with a quantitative L2 bound. -/
theorem integrable_three_terms_sq_and_integral_le
    {S : Type*} [MeasurableSpace S] {μ : Measure S}
    {c₁ c₂ c₃ e₁ e₂ e₃ : S → ℝ}
    (hc₁ : AEStronglyMeasurable c₁ μ) (hc₂ : AEStronglyMeasurable c₂ μ)
    (hc₃ : AEStronglyMeasurable c₃ μ)
    (he₁ : MemLp e₁ 2 μ) (he₂ : MemLp e₂ 2 μ) (he₃ : MemLp e₃ 2 μ)
    {C : ℝ} (h₁ : ∀ᵐ x ∂μ, |c₁ x| ≤ C) (h₂ : ∀ᵐ x ∂μ, |c₂ x| ≤ C)
    (h₃ : ∀ᵐ x ∂μ, |c₃ x| ≤ C) :
    Integrable (fun x => (c₁ x * e₁ x + c₂ x * e₂ x + c₃ x * e₃ x) ^ 2) μ ∧
    (∫ x, (c₁ x * e₁ x + c₂ x * e₂ x + c₃ x * e₃ x) ^ 2 ∂μ) ≤
      3 * C ^ 2 * ((∫ x, e₁ x ^ 2 ∂μ) + (∫ x, e₂ x ^ 2 ∂μ) +
        ∫ x, e₃ x ^ 2 ∂μ) := by
  have hsq₁ := he₁.integrable_sq
  have hsq₂ := he₂.integrable_sq
  have hsq₃ := he₃.integrable_sq
  have hsum₁₂ : Integrable (fun x => e₁ x ^ 2 + e₂ x ^ 2) μ := hsq₁.add hsq₂
  have hsum : Integrable (fun x => e₁ x ^ 2 + e₂ x ^ 2 + e₃ x ^ 2) μ :=
    hsum₁₂.add hsq₃
  have hr := hsum.const_mul (3 * C ^ 2)
  have hm := (((hc₁.mul he₁.aestronglyMeasurable).add
    (hc₂.mul he₂.aestronglyMeasurable)).add
      (hc₃.mul he₃.aestronglyMeasurable)).pow 2
  have hb : ∀ᵐ x ∂μ,
      (c₁ x * e₁ x + c₂ x * e₂ x + c₃ x * e₃ x) ^ 2 ≤
        3 * C ^ 2 * (e₁ x ^ 2 + e₂ x ^ 2 + e₃ x ^ 2) := by
    filter_upwards [h₁, h₂, h₃] with x h₁ h₂ h₃
    have hC : 0 ≤ C := (abs_nonneg (c₁ x)).trans h₁
    have hs (c e : ℝ) (h : |c| ≤ C) : (c * e) ^ 2 ≤ C ^ 2 * e ^ 2 := by
      have hcs : c ^ 2 ≤ C ^ 2 := by
        simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg c) hC).2 h
      simpa only [mul_pow] using mul_le_mul_of_nonneg_right hcs (sq_nonneg e)
    have htotal : (c₁ x * e₁ x + c₂ x * e₂ x + c₃ x * e₃ x) ^ 2 ≤
        3 * ((c₁ x * e₁ x) ^ 2 + (c₂ x * e₂ x) ^ 2 + (c₃ x * e₃ x) ^ 2) := by
      nlinarith only [sq_nonneg (c₁ x * e₁ x - c₂ x * e₂ x),
        sq_nonneg (c₁ x * e₁ x - c₃ x * e₃ x),
        sq_nonneg (c₂ x * e₂ x - c₃ x * e₃ x)]
    nlinarith only [htotal, hs (c₁ x) (e₁ x) h₁, hs (c₂ x) (e₂ x) h₂,
      hs (c₃ x) (e₃ x) h₃]
  have hi : Integrable
      (fun x => (c₁ x * e₁ x + c₂ x * e₂ x + c₃ x * e₃ x) ^ 2) μ :=
    hr.mono' hm (hb.mono fun x hx => by simpa only [Real.norm_eq_abs, abs_sq] using hx)
  refine ⟨hi, (integral_mono_ae hi hr hb).trans_eq ?_⟩
  rw [integral_const_mul, integral_add hsum₁₂ hsq₃,
    integral_add hsq₁ hsq₂]
end MeasureTheory
