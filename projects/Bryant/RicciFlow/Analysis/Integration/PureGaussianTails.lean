/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.UniformGaussianTails
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Integrability and uniform tails without a finite total-volume hypothesis -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace RicciFlow.Analysis.Integration
variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- A pure dimensional Gaussian bound gives integrability and uniformly small
absolute tails for signed measurable densities on measures of polynomial times
exponential ball growth. No total-volume or sphere-null hypothesis is used. -/
theorem integrable_and_uniform_tails_of_gaussian_bound
    (μ : ℝ → Measure X) (f : ℝ → X → ℝ) (p : X) (n : ℕ)
    {T C D B c : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) (hB : 0 ≤ B) (hc : 0 < c)
    (hball : ∀ τ ∈ Ioc (0 : ℝ) T, ∀ r : ℝ, 0 < r →
      μ τ (Metric.ball p r) ≤ ENNReal.ofReal (C * r ^ n * Real.exp (D * r)))
    (hmeas : ∀ τ ∈ Ioc (0 : ℝ) T, AEStronglyMeasurable (f τ) (μ τ))
    (hbound : ∀ τ ∈ Ioc (0 : ℝ) T, ∀ x,
      |f τ x| ≤ B * τ ^ (-(n : ℝ) / 2) * Real.exp (-dist p x ^ 2 / (c * τ))) :
    (∀ τ ∈ Ioc (0 : ℝ) T, Integrable (f τ) (μ τ)) ∧
      ∀ ε > (0 : ℝ), ∃ A₀ > (0 : ℝ), ∀ A, A₀ ≤ A → ∀ τ ∈ Ioc (0 : ℝ) T,
        (∫ x in (Metric.ball p (A * Real.sqrt τ))ᶜ, |f τ x| ∂μ τ) ≤ ε := by
  have hi (τ : ℝ) (hτ : τ ∈ Ioc (0 : ℝ) T) :
      Integrable (f τ) (μ τ) := by
    have hgauss := (integrable_and_tail_bound_at_time (μ τ) p n hC hD hc
      hτ.1 hτ.2 (show (0 : ℝ) ≤ 0 from le_rfl) (hball τ hτ)).1
    apply (hgauss.const_mul B).mono' (hmeas τ hτ)
    filter_upwards with x
    simpa only [Real.norm_eq_abs, mul_assoc] using hbound τ hτ x
  refine ⟨hi, ?_⟩
  intro ε hε
  obtain ⟨A₀, hA₀, ht⟩ := uniform_rescaled_gaussian_tails (X := X) n T hC hD hc
    (ε / (B + 1)) (div_pos hε (by positivity))
  refine ⟨A₀, hA₀, ?_⟩
  intro A hA τ hτ
  have hg := ht μ p hball A hA τ hτ
  calc
    _ ≤ ∫ x in (Metric.ball p (A * Real.sqrt τ))ᶜ,
        B * (τ ^ (-(n : ℝ) / 2) * Real.exp (-dist p x ^ 2 / (c * τ))) ∂μ τ := by
      apply integral_mono (hi τ hτ).abs.integrableOn (hg.1.const_mul B).integrableOn
      intro x
      simpa only [mul_assoc] using hbound τ hτ x
    _ = B * (∫ x in (Metric.ball p (A * Real.sqrt τ))ᶜ,
        τ ^ (-(n : ℝ) / 2) * Real.exp (-dist p x ^ 2 / (c * τ)) ∂μ τ) :=
      integral_const_mul _ _
    _ ≤ (B + 1) * (ε / (B + 1)) :=
      mul_le_mul (by linarith) hg.2.2.le hg.2.1 (by positivity)
    _ = ε := mul_div_cancel₀ ε (by positivity : B + 1 ≠ 0)

end RicciFlow.Analysis.Integration
