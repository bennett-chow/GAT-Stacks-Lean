/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.Integral.CoordinateLaw
import RicciFlow.AnalyticMMP.TerminalMetric.GaussianIntegratedBounds

/-!
# Weak limits of integrated Gaussian profile observables

Bounded continuous testing transfers both the integrated profile mass
and the absolute value of the integrated squared drift. Profile and
interval parameters are fixed before the source law converges.
-/

noncomputable section
open MeasureTheory Filter
open scoped ContDiff Topology
namespace AnalyticMMP.TerminalMetric
open GaussianCalculus
variable {J : Type*} {l : Filter J} {Ω : J → Type*} [∀ i, MeasurableSpace (Ω i)]
  {μ : (i : J) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
  {Z : (i : J) → Ω i → ℝ × ℝ} {ν : ProbabilityMeasure (ℝ × ℝ)}
/-- Weak coordinate-law convergence transfers the integrated Gaussian profile mass. -/
theorem tendsto_integrated_gaussian_profile_of_pair_law
    (hZ : ∀ i, Measurable (Z i))
    (hlaw : Tendsto (β := ProbabilityMeasure (ℝ × ℝ))
      (fun i => (⟨(μ i).map (Z i), inferInstance⟩ : ProbabilityMeasure (ℝ × ℝ))) l (𝓝 ν))
    {a b : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hca : HasCompactSupport a) (hcb : HasCompactSupport b) (L : ℝ) :
    Tendsto (fun i => ∫ x, (∫ s in (0 : ℝ)..L, gaussianPlaneProfile a b s (Z i x)) ∂μ i)
      l (𝓝 (∫ z, (∫ s in (0 : ℝ)..L, gaussianPlaneProfile a b s z) ∂(ν : Measure (ℝ × ℝ)))) := by
  obtain ⟨hc, C, hC⟩ := continuous_bounded_integrated_gaussianPlaneProfile ha hb hca hcb L
  let F := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun z : ℝ × ℝ => ∫ s in (0 : ℝ)..L, gaussianPlaneProfile a b s z) hc C
    (fun z => by simpa only [Real.norm_eq_abs] using hC z)
  exact ProbabilityMeasure.tendsto_integral_comp_of_tendsto_map hZ hlaw F

/-- Weak coordinate laws control the absolute value of the integrated drift. -/
theorem tendsto_abs_integrated_gaussian_drift_of_pair_law
    (hZ : ∀ i, Measurable (Z i))
    (hlaw : Tendsto (β := ProbabilityMeasure (ℝ × ℝ))
      (fun i => (⟨(μ i).map (Z i), inferInstance⟩ : ProbabilityMeasure (ℝ × ℝ))) l (𝓝 ν))
    {a b : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hca : HasCompactSupport a) (hcb : HasCompactSupport b) (L : ℝ) :
    Tendsto (fun i => ∫ x,
      |∫ s in (0 : ℝ)..L, planeSecondSum (gaussianPlaneProfile a b s) (Z i x)| ∂μ i)
      l (𝓝 (∫ z, |∫ s in (0 : ℝ)..L, planeSecondSum (gaussianPlaneProfile a b s) z|
        ∂(ν : Measure (ℝ × ℝ)))) := by
  obtain ⟨hc, C, hC⟩ := continuous_bounded_integrated_gaussian_planeSecondSum ha hb hca hcb L
  let F := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun z : ℝ × ℝ => |∫ s in (0 : ℝ)..L, planeSecondSum (gaussianPlaneProfile a b s) z|)
    hc.abs C (fun z => by simpa only [Real.norm_eq_abs, abs_abs] using hC z)
  exact ProbabilityMeasure.tendsto_integral_comp_of_tendsto_map hZ hlaw F
end AnalyticMMP.TerminalMetric
