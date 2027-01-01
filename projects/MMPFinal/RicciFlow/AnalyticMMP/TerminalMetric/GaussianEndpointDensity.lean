/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.AnalyticMMP.TerminalMetric.GaussianProfileTilt
import RicciFlow.MeasureTheory.Information.TiltedRelativeEntropy
import RicciFlow.MeasureTheory.Information.RelativeEntropyL1
import RicciFlow.MeasureTheory.Measure.NormalizedDensityDistance
import Mathlib.Probability.Moments.SubGaussian

/-!
# Actual Gaussian endpoint probability convergence

Coordinate alignment, the quadratic row entropy bound and source
sub-Gaussian control produce convergence to the actual exponential tilt.
The exact shifted-profile identity and the original profile mass limit
then produce the row profile normalizer, eventual actual probabilities
and absolute continuity, and convergence of their actual RN density distance.
No positive normalizer, tilt comparison or normalized endpoint witness
is supplied as an extra input.
-/

noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory Filter
open scoped ENNReal NNReal Topology ContDiff
namespace AnalyticMMP.TerminalMetric
private theorem gaussian_tilt_alignment_limits
    {ι : Type*} {l : Filter ι} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] (α ν : ∀ i, Measure (Ω i))
    [∀ i, IsProbabilityMeasure (α i)] [∀ i, IsProbabilityMeasure (ν i)]
    (X : ∀ i, Ω i → ℝ) (s : ℝ)
    (hX : ∀ i, Integrable (X i) (α i))
    (hbase : ∀ i, HasSubgaussianMGF (X i) 2 (ν i))
    (hK : ∀ i, klDiv (α i) (ν i) ≤ ENNReal.ofReal (s ^ 2 / 4))
    (halign : Tendsto (fun i => ∫ x, X i x ∂α i) l (nhds s)) :
    (∀ i, Integrable (fun x => Real.exp (s * X i x / 2)) (ν i)) ∧
    Tendsto (fun i => Real.log (∫ x, Real.exp (s * X i x / 2) ∂ν i))
      l (nhds (s ^ 2 / 4)) ∧
    Tendsto (fun i => ∫ x,
      |((α i).rnDeriv ((ν i).tilted (fun x => s * X i x / 2)) x).toReal - 1|
      ∂(ν i).tilted (fun x => s * X i x / 2)) l (nhds 0) := by
  have hexp (i : ι) : (fun x => Real.exp ((s / 2) * X i x)) =
      (fun x => Real.exp (s * X i x / 2)) := by
    funext x
    congr 1
    ring
  have he (i : ι) : Integrable (fun x => Real.exp (s * X i x / 2)) (ν i) := by
    rw [← hexp i]
    exact (hbase i).integrable_exp_mul (s / 2)
  have hf (i : ι) : Integrable (fun x => s * X i x / 2) (α i) :=
    ((hX i).const_mul s).div_const 2
  have hk (i : ι) : klDiv (α i) (ν i) ≠ ⊤ :=
    ne_of_lt ((hK i).trans_lt ENNReal.ofReal_lt_top)
  have hkR (i : ι) : (klDiv (α i) (ν i)).toReal ≤ s ^ 2 / 4 := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hK i)
    simpa only [ENNReal.toReal_ofReal (by positivity : 0 ≤ s ^ 2 / 4)] using h
  have hlog (i : ι) : Real.log (∫ x, Real.exp (s * X i x / 2) ∂ν i) ≤ s ^ 2 / 4 := by
    have h := (hbase i).cgf_le (s / 2)
    simp only [cgf, mgf, hexp i, NNReal.coe_ofNat] at h
    convert h using 1
    ring
  have hmean : Tendsto (fun i => ∫ x, s * X i x / 2 ∂α i) l
      (nhds (s ^ 2 / 4 + s ^ 2 / 4)) := by
    have h := (halign.const_mul s).div_const 2
    have hs : s * s / 2 = s ^ 2 / 4 + s ^ 2 / 4 := by ring
    simpa only [integral_div, integral_const_mul, Pi.div_def, hs] using h
  obtain ⟨_, hQ, hKL⟩ := tendsto_klDiv_tilted_of_saturation α ν
    (fun i x => s * X i x / 2) hk hf he
    (Eventually.of_forall hkR) (Eventually.of_forall hlog) hmean
  let : ∀ i, IsProbabilityMeasure ((ν i).tilted (fun x => s * X i x / 2)) :=
    fun i => isProbabilityMeasure_tilted (he i)
  exact ⟨he, hQ, tendsto_integral_abs_rnDeriv_sub_one_of_klDiv
    α (fun i => (ν i).tilted (fun x => s * X i x / 2)) hKL⟩
end AnalyticMMP.TerminalMetric

namespace AnalyticMMP.TerminalMetric
/-- Alignment and source profile mass produce actual Gaussian endpoint probability convergence. -/
theorem gaussian_endpoint_normalization_of_alignment
    {ι : Type*} {l : Filter ι} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] (α ν : ∀ i, Measure (Ω i))
    [∀ i, IsProbabilityMeasure (α i)] [∀ i, IsProbabilityMeasure (ν i)]
    (Z : ∀ i, Ω i → ℝ × ℝ) (hZ : ∀ i, Measurable (Z i)) (s : ℝ)
    (hX : ∀ i, Integrable (fun x => (Z i x).1) (α i))
    (hbase : ∀ i, HasSubgaussianMGF (fun x => (Z i x).1) 2 (ν i))
    (hK : ∀ i, klDiv (α i) (ν i) ≤ ENNReal.ofReal (s ^ 2 / 4))
    (halign : Tendsto (fun i => ∫ x, (Z i x).1 ∂α i) l (nhds s))
    {a b : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hca : HasCompactSupport a) (hcb : HasCompactSupport b)
    (ha0 : ∀ x, 0 ≤ a x) (hb0 : ∀ x, 0 ≤ b x)
    (hw : Tendsto (fun i => ∫ x, gaussianPlaneProfile a b s (Z i x) ∂ν i)
      l (nhds 1)) :
    let F := fun i x => gaussianPlaneProfile a b 0 ((Z i x).1 - s, (Z i x).2)
    let β := fun i => (α i).withDensity
      (fun x => ENNReal.ofReal (F i x / (∫ y, F i y ∂α i)))
    let γ := fun i => (ν i).withDensity (fun x => ENNReal.ofReal
      (gaussianPlaneProfile a b s (Z i x) /
        (∫ y, gaussianPlaneProfile a b s (Z i y) ∂ν i)))
    Tendsto (fun i => ∫ x, F i x ∂α i) l (nhds 1) ∧
      (∀ᶠ i in l, IsProbabilityMeasure (β i) ∧ IsProbabilityMeasure (γ i) ∧ β i ≪ γ i) ∧
      Tendsto (fun i => ∫ x, |((β i).rnDeriv (γ i) x).toReal - 1| ∂γ i) l (nhds 0) := by
  let F := fun i x => gaussianPlaneProfile a b 0 ((Z i x).1 - s, (Z i x).2)
  let κ := fun i => (ν i).tilted (fun x => s * (Z i x).1 / 2)
  let β := fun i => (α i).withDensity
    (fun x => ENNReal.ofReal (F i x / (∫ y, F i y ∂α i)))
  let γ := fun i => (ν i).withDensity (fun x => ENNReal.ofReal
    (gaussianPlaneProfile a b s (Z i x) /
      (∫ y, gaussianPlaneProfile a b s (Z i y) ∂ν i)))
  obtain ⟨he, hQ, hL1⟩ := gaussian_tilt_alignment_limits α ν
    (fun i x => (Z i x).1) s hX hbase hK halign
  let : ∀ i, IsProbabilityMeasure (κ i) := fun i => isProbabilityMeasure_tilted (he i)
  have hac (i : ι) : α i ≪ κ i :=
    ((klDiv_ne_top_iff.mp (ne_of_lt ((hK i).trans_lt ENNReal.ofReal_lt_top))).1).trans
      (absolutelyContinuous_tilted (he i))
  have hFm (i : ι) : Measurable (F i) := by
    have ha' := ha.continuous.measurable
    have hb' := hb.continuous.measurable
    dsimp only [F, gaussianPlaneProfile]
    fun_prop
  have hc : Continuous (gaussianPlaneProfile a b 0) :=
    (contDiff_gaussianPlaneProfile ha hb).continuous.comp
      (continuous_const.prodMk continuous_id)
  obtain ⟨K, hbound⟩ := HasCompactSupport.exists_bound_of_continuous
    (hasCompactSupport_gaussianPlaneProfile hca hcb 0) hc
  have hFn (i : ι) (x : Ω i) : 0 ≤ F i x := gaussianPlaneProfile_nonneg ha0 hb0 _ _
  have hFb (i : ι) (x : Ω i) : F i x ≤ K := by
    exact (le_abs_self (F i x)).trans
      (by simpa only [Real.norm_eq_abs] using hbound ((Z i x).1 - s, (Z i x).2))
  have hiα (i : ι) : Integrable (F i) (α i) :=
    (integrable_const K).mono' (hFm i).aestronglyMeasurable
      (Eventually.of_forall fun x => hbound _)
  have hiκ (i : ι) : Integrable (F i) (κ i) :=
    (integrable_const K).mono' (hFm i).aestronglyMeasurable
      (Eventually.of_forall fun x => hbound _)
  have hmass : Tendsto (fun i => ∫ x, F i x ∂κ i) l (nhds 1) :=
    tendsto_integral_shift_gaussianPlaneProfile_tilted ν Z a b s he hQ hw
  obtain ⟨hN, hNp, hZp, _⟩ := tendsto_normalized_reweight_of_density_difference α κ hac F
    (fun i => (hFm i).aestronglyMeasurable) zero_lt_one
    (fun i => Eventually.of_forall (hFn i)) (fun i => Eventually.of_forall (hFb i)) hmass hL1
  have hId (i : ι) :
      (κ i).withDensity (fun x => ENNReal.ofReal (F i x / (∫ y, F i y ∂κ i))) = γ i :=
    withDensity_normalized_shift_gaussianPlaneProfile_tilted
      (hZ i) ha.continuous hb.continuous s (he i)
  refine ⟨hN, ?_, ?_⟩
  · filter_upwards [hNp, hZp] with i hni hzi
    have hβ : IsProbabilityMeasure (β i) := isProbabilityMeasure_withDensity_normalized
      (hiα i) (Eventually.of_forall (hFn i)) hni
    have hγ : IsProbabilityMeasure (γ i) := by
      rw [← hId i]
      exact isProbabilityMeasure_withDensity_normalized
        (hiκ i) (Eventually.of_forall (hFn i)) hzi
    refine ⟨hβ, hγ, ?_⟩
    change β i ≪ γ i
    rw [← hId i]
    exact (hac i).withDensity_ofReal_div (hFm i).aemeasurable hni hzi
  · have hd := tendsto_integral_abs_rnDeriv_normalized_reweight_sub_one α κ hac F
      (fun i => (hFm i).aestronglyMeasurable) zero_lt_one
      (fun i => Eventually.of_forall (hFn i)) (fun i => Eventually.of_forall (hFb i)) hmass hL1
    change Tendsto (fun i => ∫ x,
      |((β i).rnDeriv ((κ i).withDensity
        (fun y => ENNReal.ofReal (F i y / (∫ z, F i z ∂κ i)))) x).toReal - 1|
      ∂(κ i).withDensity (fun y => ENNReal.ofReal (F i y / (∫ z, F i z ∂κ i))))
      l (nhds 0) at hd
    simpa only [hId] using hd
end AnalyticMMP.TerminalMetric
