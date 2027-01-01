/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.AnalyticMMP.TerminalMetric.GaussianTransport

/-!
# Bounded continuous integrated Gaussian profiles

For each fixed longitudinal interval, both the profile integral and the
signed squared-drift integral are bounded continuous plane functions.
This justifies weak-law testing after integration in the parameter.
-/

noncomputable section
open MeasureTheory
open scoped ContDiff
namespace AnalyticMMP.TerminalMetric
open GaussianCalculus
/-- Integrating a compact Gaussian profile gives a bounded continuous plane function. -/
theorem continuous_bounded_integrated_gaussianPlaneProfile
    {a b : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hca : HasCompactSupport a) (hcb : HasCompactSupport b) (L : ℝ) :
    Continuous (fun z : ℝ × ℝ => ∫ s in (0 : ℝ)..L, gaussianPlaneProfile a b s z) ∧
      ∃ C : ℝ, ∀ z : ℝ × ℝ, |∫ s in (0 : ℝ)..L, gaussianPlaneProfile a b s z| ≤ C := by
  have hc : Continuous (fun p : (ℝ × ℝ) × ℝ => gaussianPlaneProfile a b p.2 p.1) :=
    (contDiff_gaussianPlaneProfile ha hb).continuous.comp continuous_swap
  refine ⟨intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun z s => gaussianPlaneProfile a b s z) hc (continuous_const (y := L)), ?_⟩
  obtain ⟨C, _, hC⟩ := exists_uniform_bound_gaussianPlaneProfile ha hb hca hcb
    (isCompact_uIcc (a := (0 : ℝ)) (b := L))
  refine ⟨C * |L|, fun z => ?_⟩
  have hbound := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun s => gaussianPlaneProfile a b s z) (a := 0) (b := L)
    (fun s hs => by
      simpa only [Real.norm_eq_abs] using hC s (Set.uIoc_subset_uIcc hs) z)
  simpa only [Real.norm_eq_abs, sub_zero] using hbound

/-- The integrated squared Gaussian drift is bounded and continuous, before absolute values. -/
theorem continuous_bounded_integrated_gaussian_planeSecondSum
    {a b : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hca : HasCompactSupport a) (hcb : HasCompactSupport b) (L : ℝ) :
    Continuous (fun z : ℝ × ℝ =>
      ∫ s in (0 : ℝ)..L, planeSecondSum (gaussianPlaneProfile a b s) z) ∧
      ∃ C : ℝ, ∀ z : ℝ × ℝ,
        |∫ s in (0 : ℝ)..L, planeSecondSum (gaussianPlaneProfile a b s) z| ≤ C := by
  have ha' := (contDiff_infty_iff_deriv.mp ha).2
  have hb' := (contDiff_infty_iff_deriv.mp hb).2
  obtain ⟨C₁, _, hC₁⟩ := exists_uniform_bound_gaussianPlaneProfile
    (contDiff_infty_iff_deriv.mp ha').2 hb hca.deriv.deriv hcb
    (isCompact_uIcc (a := (0 : ℝ)) (b := L))
  obtain ⟨C₂, _, hC₂⟩ := exists_uniform_bound_gaussianPlaneProfile
    ha (contDiff_infty_iff_deriv.mp hb').2 hca hcb.deriv.deriv
    (isCompact_uIcc (a := (0 : ℝ)) (b := L))
  refine ⟨continuous_integrated_planeSecondSum ha hb L, (C₁ + C₂) * |L|, fun z => ?_⟩
  have hbound := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun s => planeSecondSum (gaussianPlaneProfile a b s) z) (a := 0) (b := L)
    (fun s hs => by
      rw [Real.norm_eq_abs, planeSecondSum, driftDerivative_x_twice_gaussianPlaneProfile ha,
        driftDerivative_y_twice_gaussianPlaneProfile hb]
      exact (abs_add_le _ _).trans
        (add_le_add (hC₁ s (Set.uIoc_subset_uIcc hs) _) (hC₂ s (Set.uIoc_subset_uIcc hs) _)))
  simpa only [Real.norm_eq_abs, sub_zero] using hbound
end AnalyticMMP.TerminalMetric
