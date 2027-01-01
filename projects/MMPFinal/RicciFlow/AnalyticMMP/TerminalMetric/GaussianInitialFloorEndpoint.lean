/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.AnalyticMMP.TerminalMetric.GaussianEndpointWidthCost
import RicciFlow.MeasureTheory.MetricMeanDistance.FixedFloorLimit
import RicciFlow.MeasureTheory.Measure.InitialFloorDensity

/-!
# Actual Gaussian floor endpoint bound

The floor is exactly the trajectory density with one initial normalizer.
Actual source mass limits at zero and at the endpoint, the linear-width
profile estimate and the transport background bound produce its endpoint
cost. The source limit is taken with shift, width and floor fixed.
-/

noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory Filter GaussianCalculus
open scoped NNReal ENNReal Topology ContDiff
namespace AnalyticMMP.TerminalMetric
/-- Actual fixed-initial Gaussian floors inherit the linear-width endpoint bound. -/
theorem eventually_gaussian_initial_floor_endpoint_cost_le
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
    ∀ R : ℝ, 1 ≤ R → ∀ ε : ℝ, 0 < ε →
    let q := fun i => initiallyNormalizedFloorDensity (ν i)
      (fun t x => gaussianPlaneProfile a (rescaledDensity b R) t (Z i x)) ε
    ∀ δ > 0, ∀ᶠ i in l,
      metricMeanDistance ((ν i).withDensity (fun x => ENNReal.ofReal (q i s x))) (α i) ≤
        ENNReal.ofReal ((2 * A + Real.sqrt (4 * Real.log (2 * K)) +
          2 * Real.sqrt Q * R + ε * (2 * A + |s|)) / (1 + ε) + δ) := by
  intro R hR ε hε
  by_cases hl : l = ⊥
  · simp only [hl, eventually_bot, implies_true]
  let : NeBot l := ⟨hl⟩
  have hA0 : 0 ≤ A := by
    obtain ⟨i, hi⟩ := hA.exists
    exact (integral_nonneg fun x => dist_nonneg).trans hi
  have hRp : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hbR := contDiff_rescaledDensity hb R
  have hcR := hasCompactSupport_rescaledDensity hcb hRp
  have hR0 := rescaledDensity_nonneg hb0 hRp.le
  have hbR1 : (∫ x, rescaledDensity b R x) = 1 := by
    rw [integral_rescaledDensity b hRp, hb1]
  have hmass (t : ℝ) := tendsto_gaussian_profile_mass_one
    hZ hlaw ha hbR hca hcR ha0 hR0 ha1 hbR1 t
  have hback : ∀ᶠ i in l, metricMeanDistance (ν i) (α i) ≤
      ENNReal.ofReal (2 * A + |s|) := by
    filter_upwards [hA, hW] with i hAi hWi
    have hi := (hrow i _ (LipschitzWith.dist_right (o i))).memLp_and_integral_sq_le_of_centered
    have hd := metricMeanDistance_le_two_mul_first_moment_add_transport
      (⟨α i, inferInstance⟩ : ProbabilityMeasure (Ω i))
      (⟨ν i, inferInstance⟩ : ProbabilityMeasure (Ω i)) (o i) (abs_nonneg s)
      (hi.1.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)) hWi
    change metricMeanDistance (ν i) (α i) ≤
      ENNReal.ofReal (2 * (∫ x, dist (o i) x ∂α i) + |s|) at hd
    exact hd.trans (ENNReal.ofReal_le_ofReal (by linarith))
  have hcost := eventually_gaussian_endpoint_cost_le_affine_width
    α ν o Z hZ s hrow hsource hLip hcenter hKL halign hlaw
    ha hb hca hcb ha0 hb0 ha1 hb1 hK hQ hbound hA hW R hR
  have ht := eventually_metricMeanDistance_withDensity_floor_le
    ν α (fun i x => gaussianPlaneProfile a (rescaledDensity b R) s (Z i x))
    (fun i => Eventually.of_forall fun x => gaussianPlaneProfile_nonneg ha0 hR0 _ _)
    (add_pos zero_lt_one hε) hε.le
    (show 0 ≤ 2 * A + Real.sqrt (4 * Real.log (2 * K)) + 2 * Real.sqrt Q * R by positivity)
    (show 0 ≤ 2 * A + |s| by positivity)
    ((hmass 0).add_const ε) (hmass s) hcost hback
  simpa only [initiallyNormalizedFloorDensity] using ht
end AnalyticMMP.TerminalMetric
