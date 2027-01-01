/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.GaussianAnnularTails
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # The exact normalized time-scale Gaussian-tail contract -/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace RicciFlow.Analysis.Integration
variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- Exact time-scale normalization: integrability and a quantitative tail bound
for the same actual measure, using `τ ^ (-n/2)` and radius `A * sqrt τ`. -/
theorem integrable_and_tail_bound_at_time
    (μ : Measure X) (p : X) (n : ℕ) {C D c τ T A : ℝ}
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hc : 0 < c) (hτ : 0 < τ) (hτT : τ ≤ T)
    (hA : 0 ≤ A)
    (hball : ∀ r : ℝ, 0 < r → μ (Metric.ball p r) ≤
      ENNReal.ofReal (C * r ^ n * Real.exp (D * r))) :
    Integrable (fun x => τ ^ (-(n : ℝ) / 2) * Real.exp (-dist p x ^ 2 / (c * τ))) μ ∧
      (∫ x in (Metric.ball p (A * Real.sqrt τ))ᶜ,
        τ ^ (-(n : ℝ) / 2) * Real.exp (-dist p x ^ 2 / (c * τ)) ∂μ) ≤
        Real.exp (-A ^ 2 / (2 * c)) * gaussianGrowthBound n C D (2 * c) (Real.sqrt T) := by
  have hp : (Real.sqrt τ ^ n)⁻¹ = τ ^ (-(n : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hτ.le, neg_div, Real.rpow_neg hτ.le]
    congr 2
    ring
  have hi := integrable_scaled_gaussian_of_ball_growth μ p n hC hD hc
    (Real.sqrt_pos.mpr hτ) (Real.sqrt_le_sqrt hτT) hball
  have hb := integral_scaled_gaussian_tail_le μ p n hC hD hc
    (Real.sqrt_pos.mpr hτ) (Real.sqrt_le_sqrt hτT) hA hball
  simpa only [hp, Real.sq_sqrt hτ.le] using And.intro hi hb

/-- Revision 48 uniform rescaled Gaussian tails. The cutoff is chosen before
any measure family, pole or positive time scale, from only the numerical growth
data and the requested error. No PDE or sphere-null hypothesis is used. -/
theorem uniform_rescaled_gaussian_tails (n : ℕ) {C D c : ℝ} (T : ℝ)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hc : 0 < c) :
    ∀ ε : ℝ, 0 < ε → ∃ A₀ : ℝ, 0 < A₀ ∧
      ∀ (μ : ℝ → Measure X) (p : X),
        (∀ τ ∈ Ioc (0 : ℝ) T, ∀ r : ℝ, 0 < r → μ τ (Metric.ball p r) ≤
          ENNReal.ofReal (C * r ^ n * Real.exp (D * r))) →
        ∀ A : ℝ, A₀ ≤ A → ∀ τ ∈ Ioc (0 : ℝ) T,
          Integrable (fun x => τ ^ (-(n : ℝ) / 2) *
            Real.exp (-dist p x ^ 2 / (c * τ))) (μ τ) ∧
          0 ≤ (∫ x in (Metric.ball p (A * Real.sqrt τ))ᶜ,
            τ ^ (-(n : ℝ) / 2) * Real.exp (-dist p x ^ 2 / (c * τ)) ∂μ τ) ∧
          (∫ x in (Metric.ball p (A * Real.sqrt τ))ᶜ,
            τ ^ (-(n : ℝ) / 2) * Real.exp (-dist p x ^ 2 / (c * τ)) ∂μ τ) < ε := by
  intro ε hε
  have hdecay : Tendsto (fun A : ℝ => Real.exp (-A ^ 2 / (2 * c))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, neg_div] using Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (Tendsto.atTop_div_const (show 0 < 2 * c by positivity)
        (tendsto_pow_atTop (by decide : 2 ≠ 0)))
  have hbound : Tendsto (fun A : ℝ => Real.exp (-A ^ 2 / (2 * c)) *
      gaussianGrowthBound n C D (2 * c) (Real.sqrt T)) atTop (𝓝 0) := by
    simpa only [zero_mul] using hdecay.mul_const
      (gaussianGrowthBound n C D (2 * c) (Real.sqrt T))
  obtain ⟨R, hR⟩ := eventually_atTop.mp (hbound.eventually_lt_const hε)
  refine ⟨max R 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro μ p hball A hA τ hτ
  have hAnonneg : 0 ≤ A := (le_max_right R 1).trans hA |>.trans' zero_le_one
  have h := integrable_and_tail_bound_at_time (μ τ) p n hC hD hc hτ.1 hτ.2
    hAnonneg (hball τ hτ)
  refine ⟨h.1, integral_nonneg (fun x => ?_), h.2.trans_lt (hR A ((le_max_left _ _).trans hA))⟩
  exact mul_nonneg (Real.rpow_nonneg hτ.1.le _) (Real.exp_pos _).le

end RicciFlow.Analysis.Integration
