/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.AnalyticMMP.TerminalMetric.GaussianMassNormalization
import RicciFlow.MeasureTheory.Integral.CoordinateLaw

/-!
# Fixed-slice Gaussian source mass

Every fixed compact normalized profile has source mass tending to one.
The case at translation zero supplies the fixed initial normalization
for the positive density floor. No uniform translation limit is asserted.
-/

noncomputable section
open MeasureTheory Filter
open scoped ContDiff Topology
namespace AnalyticMMP.TerminalMetric
/-- A fixed normalized Gaussian profile has source mass tending to one under the actual law. -/
theorem tendsto_gaussian_profile_mass_one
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
    (ha1 : (∫ x, a x) = 1) (hb1 : (∫ x, b x) = 1) (s : ℝ) :
    Tendsto (fun i => ∫ x, gaussianPlaneProfile a b s (Z i x) ∂μ i) l (𝓝 1) := by
  obtain ⟨C, _, hC⟩ := exists_uniform_bound_gaussianPlaneProfile
    ha hb hca hcb (isCompact_singleton : IsCompact ({s} : Set ℝ))
  have hc : Continuous (gaussianPlaneProfile a b s) :=
    ((contDiff_gaussianPlaneProfile ha hb).comp
      (contDiff_const.prodMk contDiff_id)).continuous
  let F := BoundedContinuousFunction.ofNormedAddCommGroup
    (gaussianPlaneProfile a b s) hc C
    (fun z => by simpa only [Real.norm_eq_abs] using hC s (Set.mem_singleton s) z)
  have ht := ProbabilityMeasure.tendsto_integral_comp_of_tendsto_map hZ hlaw F
  change Tendsto (fun i => ∫ x, gaussianPlaneProfile a b s (Z i x) ∂μ i) l
    (𝓝 (∫ z, gaussianPlaneProfile a b s z
      ∂volume.withDensity (fun z : ℝ × ℝ => ENNReal.ofReal (gaussianPlaneDensity z)))) at ht
  rwa [integral_gaussianPlaneProfile_eq_one ha hb hca hcb han hbn ha1 hb1 s] at ht
end AnalyticMMP.TerminalMetric
