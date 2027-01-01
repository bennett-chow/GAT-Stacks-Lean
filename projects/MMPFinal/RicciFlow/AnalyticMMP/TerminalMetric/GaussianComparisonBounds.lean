/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.AnalyticMMP.TerminalMetric.GaussianTransport

/-!
# Gaussian comparison coefficients and their source domains

Compact smooth profiles give coefficient and first-partial bounds
uniform on each compact set of translations, independently of source
coordinates. The actual squared drift sum is integrable after measurable
composition on any finite source.
-/

noncomputable section
open MeasureTheory
open scoped ContDiff
namespace AnalyticMMP.TerminalMetric
open GaussianCalculus
/-- The squared Gaussian drift sum is integrable on a finite source after measurable composition. -/
theorem integrable_planeSecondSum_gaussianPlaneProfile_comp
    {S : Type*} [MeasurableSpace S] {μ : Measure S} [IsFiniteMeasure μ]
    {a b : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hca : HasCompactSupport a) (hcb : HasCompactSupport b)
    {Z : S → ℝ × ℝ} (hZ : Measurable Z) (s : ℝ) :
    Integrable (fun x => planeSecondSum (gaussianPlaneProfile a b s) (Z x)) μ := by
  have hda := (contDiff_infty_iff_deriv.mp ha).2
  have hdb := (contDiff_infty_iff_deriv.mp hb).2
  have hi₁ := integrable_gaussianPlaneProfile_comp (μ := μ)
    (contDiff_infty_iff_deriv.mp hda).2 hb hca.deriv.deriv hcb hZ s
  have hi₂ := integrable_gaussianPlaneProfile_comp (μ := μ)
    ha (contDiff_infty_iff_deriv.mp hdb).2 hca hcb.deriv.deriv hZ s
  simp_rw [planeSecondSum, driftDerivative_x_twice_gaussianPlaneProfile ha,
    driftDerivative_y_twice_gaussianPlaneProfile hb]
  exact hi₁.add hi₂
end AnalyticMMP.TerminalMetric

noncomputable section
open scoped ContDiff
namespace AnalyticMMP.TerminalMetric
/-- Compact profiles give uniform bounds for both comparison coefficients and their partials. -/
theorem exists_uniform_bound_gaussianComparisonCoefficients
    {a b : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hca : HasCompactSupport a) (hcb : HasCompactSupport b)
    {K : Set ℝ} (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ K, ∀ z : ℝ × ℝ,
      (|deriv (fun u => gaussianPlaneProfile (deriv a) b s (u, z.2)) z.1| ≤ C ∧
       |deriv (fun u => gaussianPlaneProfile (deriv a) b s (z.1, u)) z.2| ≤ C ∧
       |gaussianPlaneProfile (deriv a) b s z| ≤ C) ∧
      (|deriv (fun u => gaussianPlaneProfile a (deriv b) s (u, z.2)) z.1| ≤ C ∧
       |deriv (fun u => gaussianPlaneProfile a (deriv b) s (z.1, u)) z.2| ≤ C ∧
       |gaussianPlaneProfile a (deriv b) s z| ≤ C) := by
  obtain ⟨CB, hCB, hbndB⟩ := exists_uniform_bound_gaussianPlaneProfile_firstDerivatives
    (contDiff_infty_iff_deriv.mp ha).2 hb hca.deriv hcb hK
  obtain ⟨CK, hCK, hbndK⟩ := exists_uniform_bound_gaussianPlaneProfile_firstDerivatives
    ha (contDiff_infty_iff_deriv.mp hb).2 hca hcb.deriv hK
  refine ⟨CB + CK, add_nonneg hCB hCK, ?_⟩
  intro s hs z
  have hb₁ := hbndB s hs z
  have hk₁ := hbndK s hs z
  have hb₂ : CB ≤ CB + CK := le_add_of_nonneg_right hCK
  have hk₂ : CK ≤ CB + CK := le_add_of_nonneg_left hCB
  exact ⟨⟨hb₁.2.1.trans hb₂, hb₁.2.2.1.trans hb₂, hb₁.1.trans hb₂⟩,
    ⟨hk₁.2.1.trans hk₂, hk₁.2.2.1.trans hk₂, hk₁.1.trans hk₂⟩⟩
end AnalyticMMP.TerminalMetric
