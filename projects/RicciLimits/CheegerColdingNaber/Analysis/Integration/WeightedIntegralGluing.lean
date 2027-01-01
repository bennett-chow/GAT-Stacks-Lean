/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

/-! Quantitative energy weights localized to a cutoff's transition region. -/
open MeasureTheory Set Filter
open scoped ENNReal

/-- A cutoff equal to one on the core charges the old energy only outside that
core. The new energy is retained with coefficient one, independently of its
pointwise size. This estimate applies to restricted and normalized measures. -/
theorem integral_convex_energy_le_outside_mass
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {A B χ : α → ℝ} {K : Set α} (hK : MeasurableSet K)
    (hA : Integrable A μ) (hB : Integrable B μ) (hχ : AEStronglyMeasurable χ μ)
    (hA0 : ∀ᵐ x ∂μ, 0 ≤ A x) (hB0 : ∀ᵐ x ∂μ, 0 ≤ B x)
    (hχ01 : ∀ᵐ x ∂μ, χ x ∈ Icc 0 1) (hχK : ∀ᵐ x ∂μ, x ∈ K → χ x = 1)
    {b : ℝ} (hb : 0 ≤ b) (hBb : ∀ᵐ x ∂μ, B x ≤ b) :
    (∫ x, χ x * A x ∂μ) + (∫ x, (1 - χ x) * B x ∂μ) ≤
      (∫ x, A x ∂μ) + b * μ.real Kᶜ := by
  have hAi : Integrable (fun x => χ x * A x) μ := by
    apply hA.mono_nonneg (hχ.mul hA.aestronglyMeasurable)
    · filter_upwards [hA0, hχ01] with x hx hcx
      exact mul_nonneg hcx.1 hx
    · filter_upwards [hA0, hχ01] with x hx hcx
      exact mul_le_of_le_one_left hx hcx.2
  have hBi : Integrable (fun x => (1 - χ x) * B x) μ := by
    apply hB.mono_nonneg ((aestronglyMeasurable_const.sub hχ).mul hB.aestronglyMeasurable)
    · filter_upwards [hB0, hχ01] with x hx hcx
      exact mul_nonneg (sub_nonneg.mpr hcx.2) hx
    · filter_upwards [hB0, hχ01] with x hx hcx
      apply mul_le_of_le_one_left hx
      change 1 - χ x ≤ 1
      linarith [hcx.1]
  have hnew : (∫ x, χ x * A x ∂μ) ≤ ∫ x, A x ∂μ := by
    apply integral_mono_ae hAi hA
    filter_upwards [hA0, hχ01] with x hx hcx
    exact mul_le_of_le_one_left hx hcx.2
  have hconst : Integrable (fun _ : α => b) μ := integrable_const b
  have hold : (∫ x, (1 - χ x) * B x ∂μ) ≤ b * μ.real Kᶜ := by
    have hh := integral_mono_ae hBi (hconst.indicator hK.compl) (by
      filter_upwards [hB0, hχ01, hχK, hBb] with x hx hcx hcore hbx
      by_cases hxK : x ∈ K
      · simp only [hcore hxK, sub_self, zero_mul]
        exact indicator_nonneg (fun _ _ => hb) x
      · rw [indicator_of_mem hxK]
        exact (mul_le_of_le_one_left hx (by linarith [hcx.1])).trans hbx)
    simpa only [integral_indicator hK.compl, integral_const, measureReal_def,
      Measure.restrict_apply_univ,
      smul_eq_mul, mul_comm] using hh
  exact add_le_add hnew hold
