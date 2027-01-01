/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.AnalyticMMP.TerminalMetric.GaussianEndpointDensity
import RicciFlow.AnalyticMMP.TerminalMetric.GaussianInitialMass
import RicciFlow.MeasureTheory.Measure.NormalizedDensityDomination
import RicciFlow.MeasureTheory.MetricMeanDistance.DominatedApproximation

/-!
# Actual Gaussian endpoint costs from the source law

The Gaussian coordinate law, entropy alignment and concentration of the
actual source rows produce a cost bound for the actual normalized
translated profile. Probability normalization, density closeness,
domination and the target second moment are derived in the proof.
The source first-moment bound may depend on the fixed shift; its moment
constant disappears in the source limit. The endpoint row's own anchored
first-moment bound is the one retained in the final cost.
-/

noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory Filter
open scoped NNReal ENNReal Topology ContDiff
namespace AnalyticMMP.TerminalMetric
/-- The actual Gaussian source law and aligned concentrated rows give endpoint product costs. -/
theorem eventually_gaussian_endpoint_cost_of_source_law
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
    {K A B : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ z, gaussianPlaneProfile a b 0 z ≤ K)
    (hA : ∀ᶠ i in l, (∫ x, dist (o i) x ∂α i) ≤ A)
    (hB : ∀ᶠ i in l, (∫ x, dist (o i) x ∂ν i) ≤ B) :
    let γ := fun i => (ν i).withDensity (fun x => ENNReal.ofReal
      (gaussianPlaneProfile a b s (Z i x) /
        (∫ y, gaussianPlaneProfile a b s (Z i y) ∂ν i)))
    ∀ δ > 0, ∀ᶠ i in l, metricMeanDistance (γ i) (α i) ≤
      ENNReal.ofReal (2 * A + Real.sqrt (4 * Real.log (2 * K)) + δ) := by
  let F := fun i x => gaussianPlaneProfile a b 0 ((Z i x).1 - s, (Z i x).2)
  let β := fun i => (α i).withDensity
    (fun x => ENNReal.ofReal (F i x / (∫ y, F i y ∂α i)))
  let γ := fun i => (ν i).withDensity (fun x => ENNReal.ofReal
    (gaussianPlaneProfile a b s (Z i x) /
      (∫ y, gaussianPlaneProfile a b s (Z i y) ∂ν i)))
  have hX (i : ι) : Integrable (fun x => (Z i x).1) (α i) :=
    ((hrow i _ (hLip i)).memLp_and_integral_sq_le_of_centered).1.integrable
      (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hbase (i : ι) : HasSubgaussianMGF (fun x => (Z i x).1) 2 (ν i) := by
    simpa only [hcenter i, sub_zero] using hsource i _ (hLip i)
  have hw := tendsto_gaussian_profile_mass_one
    hZ hlaw ha hb hca hcb ha0 hb0 ha1 hb1 s
  obtain ⟨hN, hprobs, hL1⟩ := gaussian_endpoint_normalization_of_alignment
    α ν Z hZ s hX hbase hKL halign ha hb hca hcb ha0 hb0 hw
  let C : ℝ≥0 := ⟨2 * K, mul_nonneg (by norm_num) hK⟩
  have hdom : ∀ᶠ i in l, β i ≤ (C : ℝ≥0∞) • α i := by
    have hd := eventually_withDensity_normalized_le_smul_of_mass_tendsto
      α F hK zero_lt_one
      (fun i => Eventually.of_forall fun x => hbound _) hN
    have heC : ENNReal.ofReal (2 * K) = (C : ℝ≥0∞) :=
      ENNReal.ofReal_coe_nnreal (p := C)
    simpa only [div_one, heC, β] using hd
  have hc : Continuous (gaussianPlaneProfile a b s) :=
    (contDiff_gaussianPlaneProfile ha hb).continuous.comp
      (continuous_const.prodMk continuous_id)
  obtain ⟨W, hW⟩ := HasCompactSupport.exists_bound_of_continuous
    (hasCompactSupport_gaussianPlaneProfile hca hcb s) hc
  have hWreal (z : ℝ × ℝ) : |gaussianPlaneProfile a b s z| ≤ W := by
    simpa only [Real.norm_eq_abs] using hW z
  let E : ℝ≥0 := ⟨2 * max 0 W, mul_nonneg (by norm_num) (le_max_left _ _)⟩
  have hdomν : ∀ᶠ i in l, γ i ≤ (E : ℝ≥0∞) • ν i := by
    have hd := eventually_withDensity_normalized_le_smul_of_mass_tendsto
      ν (fun i x => gaussianPlaneProfile a b s (Z i x)) (le_max_left 0 W) zero_lt_one
      (fun i => Eventually.of_forall fun x =>
        (le_abs_self _).trans ((hWreal (Z i x)).trans (le_max_right 0 W))) hw
    have heE : ENNReal.ofReal (2 * max 0 W) = (E : ℝ≥0∞) :=
      ENNReal.ofReal_coe_nnreal (p := E)
    simpa only [div_one, heE, γ] using hd
  have hmoment : ∀ᶠ i in l, MemLp (fun x => dist (o i) x) 2 (γ i) ∧
      (∫ x, dist (o i) x ^ 2 ∂γ i) ≤
        (E : ℝ) * (B ^ 2 + 4 * Real.exp (2 / 2)) := by
    filter_upwards [hdomν, hB] with i hd hi
    obtain ⟨hmem, hcost⟩ :=
      memLp_dist_and_integral_sq_le_of_subgaussian_and_domination
        (o := o i) (hsource i) hd
    refine ⟨hmem, hcost.trans ?_⟩
    have h0 : 0 ≤ ∫ x, dist (o i) x ∂ν i := integral_nonneg fun x => dist_nonneg
    have hsq : (∫ x, dist (o i) x ∂ν i) ^ 2 ≤ B ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_left
      (add_le_add hsq (le_refl (4 * Real.exp (2 / 2)))) E.coe_nonneg
  have hout := eventually_metricMeanDistance_le_of_subgaussian_domination_density_difference
    α β γ o hrow
    (hprobs.mono fun i hi => hi.1) (hprobs.mono fun i hi => hi.2.1)
    hdom (hmoment.mono fun i hi => hi.1) (hprobs.mono fun i hi => hi.2.2)
    hA (hmoment.mono fun i hi => hi.2) hL1
  have heC : (C : ℝ) = 2 * K := rfl
  simpa only [heC, NNReal.coe_ofNat, show (2 : ℝ) * 2 = 4 by norm_num, γ] using hout
end AnalyticMMP.TerminalMetric
