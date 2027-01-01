/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.GaussianEnvelopeTails

/-! # Numerical tail cutoffs independent of the metric, measure and pole -/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace RicciFlow.Analysis.Integration

/-- The radius and time cutoffs depend only on the common numerical growth
and envelope data. They are chosen before any metric, measure or pole. -/
theorem exists_uniform_gaussian_envelope_cutoffs (n : ℕ)
    {C V B c : ℝ} (H : ℝ) (hV : 0 ≤ V) (hB : 0 ≤ B) (hc : 0 < c)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ A₀ > 0, ∃ δ > 0, ∀ A ≥ A₀, ∀ τ ∈ Ioc (0 : ℝ) δ,
      B * (Real.exp (-A ^ 2 / (2 * c)) * gaussianGrowthBound n C 0 (2 * c) (Real.sqrt H)) +
        B * Real.sqrt τ * V < ε := by
  have hdecay : Tendsto (fun A : ℝ => Real.exp (-A ^ 2 / (2 * c))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, neg_div] using Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (Tendsto.atTop_div_const (show 0 < 2 * c by positivity)
        (tendsto_pow_atTop (by decide : 2 ≠ 0)))
  have hlim : Tendsto (fun A : ℝ => B * (Real.exp (-A ^ 2 / (2 * c)) *
      gaussianGrowthBound n C 0 (2 * c) (Real.sqrt H))) atTop (𝓝 0) := by
    simpa only [zero_mul, mul_zero] using
      (hdecay.mul_const (gaussianGrowthBound n C 0 (2 * c) (Real.sqrt H))).const_mul B
  obtain ⟨R, hR⟩ := eventually_atTop.mp
    (hlim.eventually_lt_const (by linarith : (0 : ℝ) < ε / 2))
  let q := ε / (2 * (B + 1) * (V + 1))
  have hq : 0 < q := by dsimp only [q]; positivity
  refine ⟨max R 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), q ^ 2,
    sq_pos_of_pos hq, ?_⟩
  intro A hA τ hτ
  have hroot : Real.sqrt τ ≤ q := Real.sqrt_le_iff.mpr ⟨hq.le, hτ.2⟩
  have herr : B * Real.sqrt τ * V ≤ ε / 2 := by
    calc
      _ ≤ (B + 1) * q * (V + 1) := by gcongr <;> linarith
      _ = ε / 2 := by dsimp only [q]; field_simp
  have hmain := hR A ((le_max_left _ _).trans hA)
  linarith only [hmain, herr]

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- A signed measurable density with the stated Gaussian envelope has an
explicit absolute-tail bound using only the numerical growth data. -/
theorem absolute_tail_le_of_gaussian_envelope
    (μ : Measure X) [IsFiniteMeasure μ] (f : X → ℝ) (p : X) (n : ℕ)
    {C V B c τ H A : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B) (hc : 0 < c)
    (hτ : 0 < τ) (hτH : τ ≤ H) (hA : 0 ≤ A)
    (hvol : (μ univ).toReal ≤ V)
    (hball : ∀ r : ℝ, 0 < r → μ (Metric.ball p r) ≤ ENNReal.ofReal (C * r ^ n))
    (hmeas : AEStronglyMeasurable f μ)
    (hbound : ∀ x, |f x| ≤ B * τ ^ (-(n : ℝ) / 2) *
      Real.exp (-dist p x ^ 2 / (c * τ)) + B * Real.sqrt τ) :
    Integrable f μ ∧
      (∫ x in (Metric.ball p (A * Real.sqrt τ))ᶜ, |f x| ∂μ) ≤
        B * (Real.exp (-A ^ 2 / (2 * c)) * gaussianGrowthBound n C 0 (2 * c) (Real.sqrt H)) +
          B * Real.sqrt τ * V := by
  have hg := integrable_and_tail_bound_at_time μ p n hC (by norm_num : 0 ≤ (0 : ℝ))
    hc hτ hτH hA (by
      intro r hr
      simpa only [zero_mul, Real.exp_zero, mul_one] using hball r hr)
  let G (x : X) := τ ^ (-(n : ℝ) / 2) * Real.exp (-dist p x ^ 2 / (c * τ))
  have hGi : Integrable G μ := hg.1
  have henv : Integrable (fun x => B * G x + B * Real.sqrt τ) μ :=
    (hGi.const_mul B).add (integrable_const _)
  have hf : Integrable f μ := henv.mono' hmeas (by
    filter_upwards with x
    simpa only [Real.norm_eq_abs, G, mul_assoc] using hbound x)
  refine ⟨hf, ?_⟩
  calc
    _ ≤ ∫ x in (Metric.ball p (A * Real.sqrt τ))ᶜ, B * G x + B * Real.sqrt τ ∂μ := by
      apply integral_mono hf.abs.integrableOn henv.integrableOn
      intro x
      simpa only [G, mul_assoc] using hbound x
    _ = B * (∫ x in (Metric.ball p (A * Real.sqrt τ))ᶜ, G x ∂μ) +
        (μ ((Metric.ball p (A * Real.sqrt τ))ᶜ)).toReal * (B * Real.sqrt τ) := by
      rw [integral_add (hGi.const_mul B).integrableOn (integrable_const _), integral_const_mul]
      simp only [integral_const, Measure.real, Measure.restrict_apply_univ, smul_eq_mul]
    _ ≤ B * (Real.exp (-A ^ 2 / (2 * c)) *
        gaussianGrowthBound n C 0 (2 * c) (Real.sqrt H)) + B * Real.sqrt τ * V := by
      apply add_le_add (mul_le_mul_of_nonneg_left hg.2 hB)
      calc
        _ ≤ V * (B * Real.sqrt τ) := by
          apply mul_le_mul_of_nonneg_right _ (mul_nonneg hB (Real.sqrt_nonneg _))
          exact (ENNReal.toReal_mono (measure_ne_top _ _)
            (measure_mono (subset_univ _))).trans hvol
        _ = _ := by ring

end RicciFlow.Analysis.Integration
