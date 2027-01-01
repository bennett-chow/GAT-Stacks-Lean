/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.AnalyticMMP.TerminalMetric.GaussianProfileWeakLimit
import RicciFlow.AnalyticMMP.TerminalMetric.GaussianMassNormalization

/-!
# Exact source mass limit and sharp Gaussian cancellation limit

Weak convergence of actual plane-coordinate laws gives the longitudinal
mass and absolute integrated drift limits for every fixed pair of profile
scales. The latter limit has the already verified sharp boundary and
transverse budget. No selected-clock family is constructed here.
-/

noncomputable section
open MeasureTheory Filter
open scoped ContDiff Topology
namespace AnalyticMMP.TerminalMetric
open GaussianCalculus
/-- Gaussian coordinate laws give the exact mass limit and the sharp integrated drift budget. -/
theorem gaussian_profile_limits_of_pair_law
    {J : Type*} {l : Filter J} {Ω : J → Type*} [∀ i, MeasurableSpace (Ω i)]
    {μ : (i : J) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
    {Z : (i : J) → Ω i → ℝ × ℝ} (hZ : ∀ i, Measurable (Z i))
    (hlaw : Tendsto (β := ProbabilityMeasure (ℝ × ℝ))
      (fun i => (⟨(μ i).map (Z i), inferInstance⟩ : ProbabilityMeasure (ℝ × ℝ))) l
      (𝓝 (⟨volume.withDensity (fun z : ℝ × ℝ => ENNReal.ofReal (gaussianPlaneDensity z)),
        isProbabilityMeasure_gaussianPlaneDensity⟩ : ProbabilityMeasure (ℝ × ℝ))))
    {a b : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hca : HasCompactSupport a) (hcb : HasCompactSupport b)
    (han : ∀ x, 0 ≤ a x) (hbn : ∀ x, 0 ≤ b x)
    (ha1 : (∫ x, a x) = 1) (hb1 : (∫ x, b x) = 1)
    {L R : ℝ} (hL : 0 ≤ L) (hR : 0 < R) :
    let bR := rescaledDensity b R
    let γ := volume.withDensity (fun z : ℝ × ℝ => ENNReal.ofReal (gaussianPlaneDensity z))
    let c := ∫ z, |∫ s in (0 : ℝ)..L, planeSecondSum (gaussianPlaneProfile a bR s) z| ∂γ
    Tendsto (fun i => ∫ x, (∫ s in (0 : ℝ)..L, gaussianPlaneProfile a bR s (Z i x)) ∂μ i)
      l (𝓝 L) ∧
    Tendsto (fun i => ∫ x,
      |∫ s in (0 : ℝ)..L, planeSecondSum (gaussianPlaneProfile a bR s) (Z i x)| ∂μ i)
      l (𝓝 c) ∧
    c ≤ 2 * (∫ x, |deriv a x|) + L / R ^ 2 * (∫ y, |deriv (deriv b) y|) := by
  let bR := rescaledDensity b R
  have hbR := contDiff_rescaledDensity hb R
  have hcbR := hasCompactSupport_rescaledDensity hcb hR
  have hbRn := rescaledDensity_nonneg hbn hR.le
  have hbR1 : (∫ x, bR x) = 1 := (integral_rescaledDensity b hR).trans hb1
  have hmass := tendsto_integrated_gaussian_profile_of_pair_law hZ hlaw ha hbR hca hcbR L
  have hmassval := integral_integrated_gaussianPlaneProfile_eq_length
    ha hbR hca hcbR han hbRn ha1 hbR1 hL
  have hmass' : Tendsto
      (fun i => ∫ x, (∫ s in (0 : ℝ)..L, gaussianPlaneProfile a bR s (Z i x)) ∂μ i)
      l (𝓝 L) := by
    convert hmass using 1
    exact congrArg nhds hmassval.symm
  exact ⟨hmass',
    tendsto_abs_integrated_gaussian_drift_of_pair_law hZ hlaw ha hbR hca hcbR L,
    (gaussian_profile_cancellation ha hb hca hcb han hbn ha1 hb1 hL hR).2⟩
end AnalyticMMP.TerminalMetric
