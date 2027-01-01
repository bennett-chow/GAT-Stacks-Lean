/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.AnalyticMMP.TerminalMetric.GaussianEndpointTransport
import RicciFlow.Analysis.Integration.TranslatedProfile

/-!
# Linear-width actual Gaussian endpoint costs

A common exponential profile bound K exp(Q R^2), with constants chosen
from the fixed compact profiles, gives actual endpoint cost at most
2 A + sqrt(4 log(2 K)) + 2 sqrt(Q) R plus any positive source-limit error.
The same K,Q may be used at every longitudinal shift. The result takes
the source limit at each fixed width, not a uniform limit in width.
-/

noncomputable section
namespace AnalyticMMP.TerminalMetric
private theorem gaussian_width_sqrt_log_bound {K Q R : ℝ}
    (hK : 1 ≤ K) (hQ : 0 ≤ Q) (hR : 0 ≤ R) :
    Real.sqrt (4 * Real.log (2 * (K * Real.exp (Q * R ^ 2)))) ≤
      Real.sqrt (4 * Real.log (2 * K)) + 2 * Real.sqrt Q * R := by
  have hKp : 0 < 2 * K := by linarith
  have hlog : Real.log (2 * (K * Real.exp (Q * R ^ 2))) =
      Real.log (2 * K) + Q * R ^ 2 := by
    rw [← mul_assoc, Real.log_mul hKp.ne' (Real.exp_ne_zero _), Real.log_exp]
  rw [hlog, Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have hlog0 : 0 ≤ 4 * Real.log (2 * K) :=
    mul_nonneg (by norm_num) (Real.log_nonneg (by linarith))
  have h1 := Real.sq_sqrt hlog0
  have h2 := Real.sq_sqrt hQ
  have hcross : 0 ≤ Real.sqrt (4 * Real.log (2 * K)) * (2 * Real.sqrt Q * R) := by
    positivity
  nlinarith
end AnalyticMMP.TerminalMetric

open MeasureTheory ProbabilityTheory InformationTheory Filter GaussianCalculus
open scoped NNReal ENNReal Topology ContDiff
namespace AnalyticMMP.TerminalMetric
/-- Uniform profile-width control gives a linear-width actual endpoint cost. -/
theorem eventually_gaussian_endpoint_cost_le_affine_width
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
    {K Q A : ℝ} (hK : 1 ≤ K) (hQ : 0 ≤ Q)
    (hbound : ∀ R : ℝ, 1 ≤ R → ∀ z,
      gaussianPlaneProfile a (rescaledDensity b R) 0 z ≤ K * Real.exp (Q * R ^ 2))
    (hA : ∀ᶠ i in l, (∫ x, dist (o i) x ∂α i) ≤ A)
    (hW : ∀ᶠ i in l, ProbabilityMeasure.wassersteinOne
      (⟨α i, inferInstance⟩ : ProbabilityMeasure (Ω i))
      (⟨ν i, inferInstance⟩ : ProbabilityMeasure (Ω i)) ≤ ENNReal.ofReal |s|) :
    ∀ R : ℝ, 1 ≤ R →
    let γ := fun i => (ν i).withDensity (fun x => ENNReal.ofReal
      (gaussianPlaneProfile a (rescaledDensity b R) s (Z i x) /
        (∫ y, gaussianPlaneProfile a (rescaledDensity b R) s (Z i y) ∂ν i)))
    ∀ δ > 0, ∀ᶠ i in l, metricMeanDistance (γ i) (α i) ≤
      ENNReal.ofReal (2 * A + Real.sqrt (4 * Real.log (2 * K)) + 2 * Real.sqrt Q * R + δ) := by
  intro R hR
  have hRp : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hbR1 : (∫ x, rescaledDensity b R x) = 1 := by
    rw [integral_rescaledDensity b hRp, hb1]
  have ht := eventually_gaussian_endpoint_cost_of_transport
    α ν o Z hZ s hrow hsource hLip hcenter hKL halign hlaw
    ha (contDiff_rescaledDensity hb R) hca (hasCompactSupport_rescaledDensity hcb hRp)
    ha0 (rescaledDensity_nonneg hb0 hRp.le) ha1 hbR1
    (mul_nonneg (le_trans zero_le_one hK) (Real.exp_pos _).le) (hbound R hR) hA hW
  dsimp only
  intro δ hδ
  filter_upwards [ht δ hδ] with i hi
  apply hi.trans (ENNReal.ofReal_le_ofReal ?_)
  have hroot := gaussian_width_sqrt_log_bound hK hQ hRp.le
  linarith
end AnalyticMMP.TerminalMetric
