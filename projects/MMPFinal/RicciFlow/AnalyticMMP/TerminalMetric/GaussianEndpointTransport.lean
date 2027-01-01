/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.AnalyticMMP.TerminalMetric.GaussianEndpointCost
import RicciFlow.MeasureTheory.WassersteinOne.FirstMoment

/-!
# Actual endpoint costs with row transport

The given row Wasserstein comparison supplies the source first moment
about the endpoint's own anchor. Its shift-dependent bound is used only
to control a vanishing density error, and is absent from the final cost.
-/

noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory Filter
open scoped NNReal ENNReal Topology ContDiff
namespace AnalyticMMP.TerminalMetric
/-- Row transport supplies the source first moment for the actual Gaussian endpoint cost. -/
theorem eventually_gaussian_endpoint_cost_of_transport
    {ι : Type*} {l : Filter ι} {Ω : ι → Type*}
    [∀ i, PseudoMetricSpace (Ω i)] [∀ i, MeasurableSpace (Ω i)]
    [∀ i, BorelSpace (Ω i)] (α ν : ∀ i, Measure (Ω i))
    [∀ i, IsProbabilityMeasure (α i)] [∀ i, IsProbabilityMeasure (ν i)]
    (o : ∀ i, Ω i) (Z : ∀ i, Ω i → ℝ × ℝ)
    (hZ : ∀ i, Measurable (Z i)) (s : ℝ)
    (hrow : ∀ i, ∀ f : Ω i → ℝ, LipschitzWith 1 f →
      HasSubgaussianMGF (fun x => f x - ∫ y, f y ∂α i) 2 (α i))
    (hsource : ∀ i, ∀ f : Ω i → ℝ, LipschitzWith 1 f →
      HasSubgaussianMGF (fun x => f x - ∫ y, f y ∂ν i) 2 (ν i))
    (hLip : ∀ i, LipschitzWith 1 (fun x => (Z i x).1))
    (hcenter : ∀ i, (∫ x, (Z i x).1 ∂ν i) = 0)
    (hKL : ∀ i, klDiv (α i) (ν i) ≤ ENNReal.ofReal (s ^ 2 / 4))
    (halign : Tendsto (fun i => ∫ x, (Z i x).1 ∂α i) l (nhds s))
    (hlaw : Tendsto (β := ProbabilityMeasure (ℝ × ℝ))
      (fun i => (⟨(ν i).map (Z i), inferInstance⟩ : ProbabilityMeasure (ℝ × ℝ))) l
      (nhds (⟨volume.withDensity (fun z : ℝ × ℝ =>
        ENNReal.ofReal (gaussianPlaneDensity z)),
        isProbabilityMeasure_gaussianPlaneDensity⟩ : ProbabilityMeasure (ℝ × ℝ))))
    {a b : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hca : HasCompactSupport a) (hcb : HasCompactSupport b)
    (ha0 : ∀ x, 0 ≤ a x) (hb0 : ∀ x, 0 ≤ b x)
    (ha1 : (∫ x, a x) = 1) (hb1 : (∫ x, b x) = 1)
    {K A : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ z, gaussianPlaneProfile a b 0 z ≤ K)
    (hA : ∀ᶠ i in l, (∫ x, dist (o i) x ∂α i) ≤ A)
    (hW : ∀ᶠ i in l, ProbabilityMeasure.wassersteinOne
      (⟨α i, inferInstance⟩ : ProbabilityMeasure (Ω i))
      (⟨ν i, inferInstance⟩ : ProbabilityMeasure (Ω i)) ≤ ENNReal.ofReal |s|) :
    let γ := fun i => (ν i).withDensity (fun x => ENNReal.ofReal
      (gaussianPlaneProfile a b s (Z i x) /
        (∫ y, gaussianPlaneProfile a b s (Z i y) ∂ν i)))
    ∀ δ > 0, ∀ᶠ i in l, metricMeanDistance (γ i) (α i) ≤
      ENNReal.ofReal (2 * A + Real.sqrt (4 * Real.log (2 * K)) + δ) := by
  have hB : ∀ᶠ i in l, (∫ x, dist (o i) x ∂ν i) ≤ A + |s| := by
    filter_upwards [hA, hW] with i hAi hWi
    have hα2 :=
      (hrow i _ (LipschitzWith.dist_right (o i))).memLp_and_integral_sq_le_of_centered
    have hα : Integrable (fun x => dist (o i) x) (α i) :=
      hα2.1.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    have hmoment := ProbabilityMeasure.integrable_dist_and_integral_le_of_wassersteinOne_le
      (⟨α i, inferInstance⟩ : ProbabilityMeasure (Ω i))
      (⟨ν i, inferInstance⟩ : ProbabilityMeasure (Ω i)) (o i) (abs_nonneg s) hα hWi
    exact hmoment.2.trans (add_le_add hAi (le_refl |s|))
  exact eventually_gaussian_endpoint_cost_of_source_law
    α ν o Z hZ s hrow hsource hLip hcenter hKL halign hlaw
    ha hb hca hcb ha0 hb0 ha1 hb1 hK hbound hA hB
end AnalyticMMP.TerminalMetric
