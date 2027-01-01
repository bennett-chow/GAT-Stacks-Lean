/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Transformation.Recovered.MeasureTheory.PositiveReferenceMean
import RicciFlow.CheegerNaber2015.Scalar.Recovered.MeasureTheory.SquareMeanLimit

/-! Actual reference means normalize original scalar fields without convergence of the means. -/
noncomputable section
namespace MeasureTheory
open Filter
open scoped Topology ENNReal

/-- Square oscillation about actual positive reference means gives unit L1
normalization on another original probability measure. The means and their
inverse scales may vary with the index and need not converge. -/
theorem tendsto_unit_error_after_inverse_reference_mean
    {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)]
    (μ ν : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    [∀ i, IsProbabilityMeasure (ν i)] (f : ∀ i, X i → ℝ)
    {δ : ℝ} (hδ : δ < 1)
    (href : ∀ᶠ i in atTop, Integrable (f i) (ν i) ∧
      (∫ x, |f i x - 1| ∂ν i) ≤ δ)
    (hmeas : ∀ᶠ i in atTop, AEMeasurable (f i) (μ i)) :
    let c := fun i => ∫ y, f i y ∂ν i
    (Tendsto (fun i => ∫⁻ x, ‖f i x - c i‖ₑ ^ 2 ∂μ i) atTop (𝓝 0)) →
      (∀ᶠ i in atTop, 0 < c i ∧ 0 < (c i)⁻¹ ∧
        (c i)⁻¹ ≤ (1 - δ)⁻¹ ∧ |(c i)⁻¹ - 1| ≤ δ / (1 - δ)) ∧
      Tendsto (fun i => ∫⁻ x, ENNReal.ofReal |(c i)⁻¹ * f i x - 1| ∂μ i)
        atTop (𝓝 0) := by
  dsimp only
  intro hosc
  let c (i : ℕ) := ∫ y, f i y ∂ν i
  have hc : ∀ᶠ i in atTop, 0 < c i ∧ 0 < (c i)⁻¹ ∧
      (c i)⁻¹ ≤ (1 - δ)⁻¹ ∧ |(c i)⁻¹ - 1| ≤ δ / (1 - δ) := by
    filter_upwards [href] with i hi
    exact positive_inverse_integral_bounds_of_unit_error hi.1 hδ hi.2
  refine ⟨hc, ?_⟩
  have hf : ∀ᶠ i in atTop, AEMeasurable (fun x => ‖f i x - c i‖ₑ) (μ i) := by
    filter_upwards [hmeas] with i hi
    exact (hi.sub_const (c i)).enorm
  have hlin := tendsto_lintegral_zero_of_square_mean_zero μ
    (fun i x => ‖f i x - c i‖ₑ) hf hosc
  have hbound : ∀ᶠ i in atTop,
      (∫⁻ x, ENNReal.ofReal |(c i)⁻¹ * f i x - 1| ∂μ i) ≤
        ENNReal.ofReal ((1 - δ)⁻¹) * ∫⁻ x, ‖f i x - c i‖ₑ ∂μ i := by
    filter_upwards [hc] with i hi
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono
    intro x
    dsimp only
    have he : (c i)⁻¹ * f i x - 1 = (c i)⁻¹ * (f i x - c i) := by
      rw [mul_sub, inv_mul_cancel₀ hi.1.ne']
    rw [he, abs_mul, abs_of_pos hi.2.1, ← ofReal_norm, Real.norm_eq_abs,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr (by linarith : 0 ≤ 1 - δ))]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hi.2.2.1 (abs_nonneg _))
  have ht := ENNReal.Tendsto.const_mul hlin
    (Or.inr (ENNReal.ofReal_ne_top : ENNReal.ofReal ((1 - δ)⁻¹) ≠ ⊤))
  rw [mul_zero] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => bot_le) hbound
end MeasureTheory
