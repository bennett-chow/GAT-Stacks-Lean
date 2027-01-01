/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.AnalyticMMP.TerminalMetric.GaussianParameterDomains

/-!
# Ordinary and integrated Gaussian profile normalization

The actual variance-two plane density gives profile mass one and
longitudinally integrated mass equal to the interval length. Actual
joint integrability justifies exchanging the two integrations.
-/

noncomputable section
open MeasureTheory Filter
open scoped ContDiff ENNReal
namespace AnalyticMMP.TerminalMetric
/-- The actual Gaussian profile has ordinary integral one for probability profile factors. -/
theorem integral_gaussianPlaneProfile_eq_one
    {a b : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hca : HasCompactSupport a) (hcb : HasCompactSupport b)
    (han : ∀ x, 0 ≤ a x) (hbn : ∀ x, 0 ≤ b x)
    (ha1 : (∫ x, a x) = 1) (hb1 : (∫ x, b x) = 1) (s : ℝ) :
    (∫ z, gaussianPlaneProfile a b s z
      ∂volume.withDensity (fun z : ℝ × ℝ => ENNReal.ofReal (gaussianPlaneDensity z))) = 1 := by
  let γ := volume.withDensity (fun z : ℝ × ℝ => ENNReal.ofReal (gaussianPlaneDensity z))
  let : IsProbabilityMeasure γ := isProbabilityMeasure_gaussianPlaneDensity
  have hai : Integrable a := ha.continuous.integrable_of_hasCompactSupport hca
  have hbi : Integrable b := hb.continuous.integrable_of_hasCompactSupport hcb
  have ha1' : (∫⁻ x, ENNReal.ofReal (a x)) = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hai (Filter.Eventually.of_forall han),
      ha1, ENNReal.ofReal_one]
  have hb1' : (∫⁻ x, ENNReal.ofReal (b x)) = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hbi (Filter.Eventually.of_forall hbn),
      hb1, ENNReal.ofReal_one]
  have hwi := integrable_gaussianPlaneProfile_comp (μ := γ) ha hb hca hcb measurable_id s
  have ht := integral_eq_lintegral_of_nonneg_ae
    (μ := γ) (Filter.Eventually.of_forall (gaussianPlaneProfile_nonneg han hbn s))
    hwi.aestronglyMeasurable
  rw [lintegral_gaussianPlaneProfile_eq_one ha hb han hbn ha1' hb1' s] at ht
  simpa only [ENNReal.toReal_one] using ht
end AnalyticMMP.TerminalMetric
noncomputable section
open MeasureTheory Filter
open scoped ContDiff ENNReal
namespace AnalyticMMP.TerminalMetric
/-- The integrated normalized Gaussian profile has exactly the longitudinal interval mass. -/
theorem integral_integrated_gaussianPlaneProfile_eq_length
    {a b : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hca : HasCompactSupport a) (hcb : HasCompactSupport b)
    (han : ∀ x, 0 ≤ a x) (hbn : ∀ x, 0 ≤ b x)
    (ha1 : (∫ x, a x) = 1) (hb1 : (∫ x, b x) = 1)
    {L : ℝ} (hL : 0 ≤ L) :
    (∫ z, (∫ s in (0 : ℝ)..L, gaussianPlaneProfile a b s z)
      ∂volume.withDensity (fun z : ℝ × ℝ => ENNReal.ofReal (gaussianPlaneDensity z))) = L := by
  let γ := volume.withDensity (fun z : ℝ × ℝ => ENNReal.ofReal (gaussianPlaneDensity z))
  let : IsProbabilityMeasure γ := isProbabilityMeasure_gaussianPlaneDensity
  let ρ : Measure ℝ := volume.restrict (Set.Ioc 0 L)
  have hρ : ∀ᵐ s ∂ρ, s ∈ Set.Icc 0 L := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact ⟨hs.1.le, hs.2⟩
  have hP : Integrable (fun p : ℝ × (ℝ × ℝ) => gaussianPlaneProfile a b p.1 p.2)
      (ρ.prod γ) := by
    simpa only [mul_one, id_eq] using integrable_gaussianPlaneProfile_mul_source_prod
      ha hb hca hcb isCompact_Icc hρ measurable_id (integrable_const (μ := γ) (1 : ℝ))
  have hs := integral_integral_swap (f := fun s z => gaussianPlaneProfile a b s z) hP
  change (∫ z, (∫ s in (0 : ℝ)..L, gaussianPlaneProfile a b s z) ∂γ) = L
  simp_rw [intervalIntegral.integral_of_le hL]
  rw [← hs]
  dsimp only [γ]
  simp_rw [integral_gaussianPlaneProfile_eq_one ha hb hca hcb han hbn ha1 hb1]
  have hmass : ρ.real Set.univ = L := by
    simp only [ρ, Measure.real, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
      ENNReal.toReal_ofReal hL]
  rw [integral_const, smul_eq_mul, mul_one, hmass]
end AnalyticMMP.TerminalMetric
