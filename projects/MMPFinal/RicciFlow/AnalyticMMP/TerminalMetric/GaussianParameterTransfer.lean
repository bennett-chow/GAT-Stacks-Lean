/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.SignedParameterTransfer
import RicciFlow.AnalyticMMP.TerminalMetric.GaussianParameterDomains

/-!
# Gaussian action transfer after parameter integration

The explicit Gaussian profile supplies the product/Fubini domains.
The resulting action bound keeps the absolute value outside the
parameter integral of the squared drift. Its input is a fixed-source
fiber error estimate; it does not construct singular-flow estimates.
-/

noncomputable section
open MeasureTheory
open scoped ContDiff
namespace AnalyticMMP.TerminalMetric
open GaussianCalculus
variable {S : Type*} [MeasurableSpace S] {μ : Measure S} [IsFiniteMeasure μ]
  {ρ : Measure ℝ} [IsFiniteMeasure ρ]
/-- The actual Gaussian action transfer retains cancellation before the absolute value. -/
theorem abs_gaussian_action_transfer_after_parameter_integration
    {a b : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hca : HasCompactSupport a) (hcb : HasCompactSupport b)
    {K : Set ℝ} (hK : IsCompact K) (hρ : ∀ᵐ s ∂ρ, s ∈ K)
    {Z : S → ℝ × ℝ} (hZ : Measurable Z) {f φ : S → ℝ} {e : ℝ → ℝ} {W : ℝ}
    (hf : Integrable f μ) (hφ : AEStronglyMeasurable φ μ) (hφW : ∀ x, |φ x| ≤ W)
    (he : Integrable e ρ)
    (herr : ∀ᵐ s ∂ρ,
      |(∫ x, gaussianPlaneProfile a b s (Z x) * f x ∂μ) -
        (∫ x, gaussianPlaneProfile a b s (Z x) ∂μ) +
        (∫ x, φ x * ((1 / 2 : ℝ) * planeSecondSum (gaussianPlaneProfile a b s) (Z x)) ∂μ)| ≤
      e s) :
    |(∫ s, ∫ x, gaussianPlaneProfile a b s (Z x) * f x ∂μ ∂ρ) -
      (∫ s, ∫ x, gaussianPlaneProfile a b s (Z x) ∂μ ∂ρ)| ≤
      (∫ s, e s ∂ρ) + W / 2 *
        (∫ x, |∫ s, planeSecondSum (gaussianPlaneProfile a b s) (Z x) ∂ρ| ∂μ) := by
  have hF := integrable_gaussianPlaneProfile_mul_source_prod ha hb hca hcb hK hρ hZ hf
  have hP : Integrable (fun p : ℝ × S => gaussianPlaneProfile a b p.1 (Z p.2))
      (ρ.prod μ) := by
    simpa only [mul_one] using integrable_gaussianPlaneProfile_mul_source_prod
      ha hb hca hcb hK hρ hZ (integrable_const (1 : ℝ))
  have hG : Integrable (fun p : ℝ × S =>
      planeSecondSum (gaussianPlaneProfile a b p.1) (Z p.2)) (ρ.prod μ) := by
    simpa only [mul_one] using integrable_gaussian_planeSecondSum_mul_source_prod
      ha hb hca hcb hK hρ hZ (integrable_const (1 : ℝ))
  have ht := abs_integral_transfer_le_after_parameter_integration
    hF hP (hG.const_mul (1 / 2 : ℝ)) hφ hφW he herr
  simp only [integral_const_mul, abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at ht
  convert ht using 1
  ring
end AnalyticMMP.TerminalMetric
