/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.TimeContinuityWitness
import RicciFlow.Bamler.MetricFlow.TimeContinuityCriteria
import RicciFlow.MeasureTheory.MetricVariance.Tail
/-! # Variance continuity under a stronger concentration bound
Journal Remark 4.10: if `(μ_t)` satisfies a stronger concentration bound, for example an
integral Gaussian bound, then condition (f) of Theorem 4.9 is equivalent to (a)–(e).

The remark does not name the bound. This file uses the weakest natural one: the squared
distance is uniformly integrable near `t₀` (`HasUniformVarianceTailsAt`). Two named bounds
imply it: a uniform `k`-th moment bound with `k > 2`, and an integral Gaussian bound
`∫∫ exp(d_t² / C) dμ_t dμ_t ≤ K`.

The analytic step is a variance analogue of journal Lemma 4.3 (whose `GW_1` estimate controls
mean distances). For every radius `R`,
`Var(μ) ≤ Var(ν) + 4 R · GW_1(μ, ν) + ∫∫_{d > R} d² dμ dμ`.
With uniformly integrable tails, `GW_1` convergence therefore implies convergence of
variances; these general estimates are in `RicciFlow.MeasureTheory.MetricVariance.Tail`.
Since (a) implies `GW_1` convergence for every admissible flow, (a) implies variance
continuity of every such flow. Together with the known implication (f)⇒(a), this gives the
equivalence for every full-support witness that satisfies the bound.
-/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
universe u v
namespace Bamler.MetricFlow
variable {I : Set ℝ}

/-- Journal Remark 4.10, the stronger concentration hypothesis in its weakest form: the
squared distance is uniformly integrable for the conjugate heat flow near `t₀`. -/
def ConjugateHeatFlow.HasUniformVarianceTailsAt {F : MetricFlow.{u} I}
    (μ : F.ConjugateHeatFlow) (t₀ : I) : Prop :=
  ∀ η : ℝ≥0∞, 0 < η → ∃ R : ℝ≥0, ∀ᶠ t in 𝓝 t₀,
    metricVarianceTail (μ.probability t : Measure (F.Slice t)) R ≤ η

/-- A uniform bound near `t₀` on the independent `k`-th moments of a conjugate heat flow. -/
def ConjugateHeatFlow.HasUniformMomentBoundAt {F : MetricFlow.{u} I}
    (μ : F.ConjugateHeatFlow) (t₀ : I) (k : ℕ) : Prop :=
  ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ᶠ t in 𝓝 t₀,
    ∫⁻ x, ∫⁻ y, edist x y ^ k ∂(μ.probability t : Measure (F.Slice t))
      ∂(μ.probability t : Measure (F.Slice t)) ≤ K

/-- Journal Remark 4.10, the example named there: an integral Gaussian bound near `t₀`,
`∫∫ exp(d_t² / C) dμ_t dμ_t ≤ K`. -/
def ConjugateHeatFlow.HasGaussianIntegralBoundAt {F : MetricFlow.{u} I}
    (μ : F.ConjugateHeatFlow) (t₀ : I) : Prop :=
  ∃ (C : ℝ≥0) (K : ℝ≥0∞), 0 < C ∧ K ≠ ∞ ∧ ∀ᶠ t in 𝓝 t₀,
    ∫⁻ x, ∫⁻ y, ENNReal.ofReal (Real.exp (dist x y ^ 2 / C))
      ∂(μ.probability t : Measure (F.Slice t)) ∂(μ.probability t : Measure (F.Slice t)) ≤ K

/-- A uniform moment bound of order greater than two gives uniformly small variance tails. -/
theorem ConjugateHeatFlow.HasUniformMomentBoundAt.hasUniformVarianceTailsAt
    {F : MetricFlow.{u} I} {μ : F.ConjugateHeatFlow} {t₀ : I} {k : ℕ} (hk : 2 < k)
    (h : μ.HasUniformMomentBoundAt t₀ k) : μ.HasUniformVarianceTailsAt t₀ := by
  obtain ⟨K, hK, hbound⟩ := h
  intro η hη
  obtain ⟨R, hR⟩ := exists_metricVarianceTail_le_of_moment_le hk hK hη
  exact ⟨R, hbound.mono fun t ht => hR _ ht⟩

/-- An integral Gaussian bound gives a uniform fourth-moment bound. -/
theorem ConjugateHeatFlow.HasGaussianIntegralBoundAt.hasUniformMomentBoundAt
    {F : MetricFlow.{u} I} {μ : F.ConjugateHeatFlow} {t₀ : I}
    (h : μ.HasGaussianIntegralBoundAt t₀) : μ.HasUniformMomentBoundAt t₀ 4 := by
  obtain ⟨C, K, hC, hK, hbound⟩ := h
  refine ⟨ENNReal.ofReal (2 * (C : ℝ) ^ 2) * K, by finiteness, hbound.mono fun t ht => ?_⟩
  calc
    _ ≤ ∫⁻ x, ∫⁻ y, ENNReal.ofReal (2 * (C : ℝ) ^ 2) *
        ENNReal.ofReal (Real.exp (dist x y ^ 2 / C)) ∂(μ.probability t : Measure (F.Slice t))
        ∂(μ.probability t : Measure (F.Slice t)) :=
      lintegral_mono fun x => lintegral_mono fun y => edist_pow_four_le_gaussian hC x y
    _ = ENNReal.ofReal (2 * (C : ℝ) ^ 2) * ∫⁻ x, ∫⁻ y,
        ENNReal.ofReal (Real.exp (dist x y ^ 2 / C)) ∂(μ.probability t : Measure (F.Slice t))
        ∂(μ.probability t : Measure (F.Slice t)) := by
      simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ _ := by gcongr

/-- An integral Gaussian bound gives uniformly small variance tails. -/
theorem ConjugateHeatFlow.HasGaussianIntegralBoundAt.hasUniformVarianceTailsAt
    {F : MetricFlow.{u} I} {μ : F.ConjugateHeatFlow} {t₀ : I}
    (h : μ.HasGaussianIntegralBoundAt t₀) : μ.HasUniformVarianceTailsAt t₀ :=
  h.hasUniformMomentBoundAt.hasUniformVarianceTailsAt (by norm_num)

/-- Slices of uniformly bounded diameter near `t₀` give an integral Gaussian bound for every
conjugate heat flow. -/
theorem ConjugateHeatFlow.hasGaussianIntegralBoundAt_of_bounded {F : MetricFlow.{u} I}
    (μ : F.ConjugateHeatFlow) (t₀ : I) (D : ℝ)
    (hD : ∀ᶠ t in 𝓝 t₀, ∀ x y : F.Slice t, dist x y ≤ D) :
    μ.HasGaussianIntegralBoundAt t₀ := by
  refine ⟨1, ENNReal.ofReal (Real.exp (D ^ 2)), one_pos, ENNReal.ofReal_ne_top,
    hD.mono fun t ht => ?_⟩
  calc
    _ ≤ ∫⁻ _ : F.Slice t, ∫⁻ _ : F.Slice t, ENNReal.ofReal (Real.exp (D ^ 2))
        ∂(μ.probability t : Measure (F.Slice t)) ∂(μ.probability t : Measure (F.Slice t)) := by
      refine lintegral_mono fun x => lintegral_mono fun y => ENNReal.ofReal_le_ofReal ?_
      apply Real.exp_le_exp.mpr
      have h0 : 0 ≤ dist x y := dist_nonneg
      have h1 := ht x y
      simp only [NNReal.coe_one, div_one]
      nlinarith
    _ = _ := by simp

end Bamler.MetricFlow

namespace Bamler.MetricFlow
variable {I : Set ℝ}

/-- For one conjugate heat flow, `GW_1` convergence of its slices with uniformly integrable
squared distances implies continuity of its variance. -/
theorem ConjugateHeatFlow.continuousAt_metricVariance_of_tendsto_gromovWassersteinOne
    (F : MetricFlow.{u} I) (μ : F.ConjugateHeatFlow) (t₀ : I)
    (hfin : metricVariance (μ.probability t₀ : Measure (F.Slice t₀)) (μ.probability t₀) ≠ ∞)
    (hGW : Tendsto (fun t => gromovWassersteinOne (μ.probability t) (μ.probability t₀))
      (𝓝 t₀) (𝓝 0))
    (hUI : μ.HasUniformVarianceTailsAt t₀) :
    ContinuousAt (fun t => (metricVariance (μ.probability t : Measure (F.Slice t))
      (μ.probability t)).toReal) t₀ := by
  have h := tendsto_metricVariance_of_tendsto_gromovWassersteinOne (l := 𝓝 t₀)
    (X := fun t => F.Slice t) (fun t => μ.probability t) (μ.probability t₀) hfin hGW
    (fun η hη => by
      obtain ⟨R, hR⟩ := hUI η hη
      exact ⟨R, hR, hR.self_of_nhds⟩)
  exact (ENNReal.tendsto_toReal hfin).comp h

/-- Journal Remark 4.10, (a)⇒(f) for a given flow: on a concentrated metric flow that is
continuous at `t₀`, every admissible conjugate heat flow with uniformly integrable squared
distances near `t₀` has variance continuous at `t₀`. No support assumption is needed. -/
theorem IsTimeContinuousAt.continuousAt_metricVariance_of_hasUniformVarianceTailsAt
    (F : MetricFlow.{u} I) {H : ℝ≥0} (hF : F.IsHConcentrated H) (t₀ : I)
    (hc : F.IsTimeContinuousAt t₀) {J : Set ℝ} (hJI : J ⊆ I) (h₀ : (t₀ : ℝ) ∈ J)
    (μ : (F.restrict hJI).ConjugateHeatFlow)
    (hfin : ∀ t, metricVariance
      (μ.probability t : Measure ((F.restrict hJI).Slice t)) (μ.probability t) ≠ ∞)
    (hUI : μ.HasUniformVarianceTailsAt ⟨t₀, h₀⟩) :
    ContinuousAt (fun t => (metricVariance
      (μ.probability t : Measure ((F.restrict hJI).Slice t)) (μ.probability t)).toReal)
      ⟨t₀, h₀⟩ :=
  μ.continuousAt_metricVariance_of_tendsto_gromovWassersteinOne (F.restrict hJI) ⟨t₀, h₀⟩
    (hfin _) ((F.isTimeContinuousAt_iff_tendsto_gromovWassersteinOne hF t₀).mp hc
      J hJI h₀ μ hfin) hUI

/-- Journal Remark 4.10: for a local full-support finite-variance witness whose squared
distances are uniformly integrable near `t₀`, continuity of its variance at `t₀` is
equivalent to time continuity of the flow at `t₀`. -/
theorem isTimeContinuousAt_iff_continuousAt_metricVariance_of_hasUniformVarianceTailsAt
    (F : MetricFlow.{u} I) {H : ℝ≥0} (hF : F.IsHConcentrated H) (t₀ : I)
    {J : Set ℝ} (hJI : J ⊆ I) (h₀ : (t₀ : ℝ) ∈ J)
    {ε : ℝ} (hε : 0 < ε)
    (hnear : I ∩ Ioo ((t₀ : ℝ) - ε) ((t₀ : ℝ) + ε) ⊆ J)
    (ν : (F.restrict hJI).ConjugateHeatFlow)
    (hfin : ∀ T, metricVariance
      (ν.probability T : Measure ((F.restrict hJI).Slice T)) (ν.probability T) ≠ ∞)
    (hsupport : (ν.probability ⟨t₀, h₀⟩ :
      Measure ((F.restrict hJI).Slice ⟨t₀, h₀⟩)).support = univ)
    (hUI : ν.HasUniformVarianceTailsAt ⟨t₀, h₀⟩) :
    F.IsTimeContinuousAt t₀ ↔
      ContinuousAt (fun t => (metricVariance
        (ν.probability t : Measure ((F.restrict hJI).Slice t))
        (ν.probability t)).toReal) ⟨t₀, h₀⟩ :=
  ⟨fun hc => hc.continuousAt_metricVariance_of_hasUniformVarianceTailsAt F hF t₀ hJI h₀ ν
      hfin hUI,
    F.isTimeContinuousAt_of_local_fullSupport_variance_continuous hF t₀ hJI h₀ hε hnear ν
      hfin hsupport⟩

/-- Journal Remark 4.10 with the named example: for a local full-support finite-variance
witness with an integral Gaussian bound near `t₀`, continuity of its variance at `t₀` is
equivalent to time continuity of the flow at `t₀`. -/
theorem isTimeContinuousAt_iff_continuousAt_metricVariance_of_hasGaussianIntegralBoundAt
    (F : MetricFlow.{u} I) {H : ℝ≥0} (hF : F.IsHConcentrated H) (t₀ : I)
    {J : Set ℝ} (hJI : J ⊆ I) (h₀ : (t₀ : ℝ) ∈ J)
    {ε : ℝ} (hε : 0 < ε)
    (hnear : I ∩ Ioo ((t₀ : ℝ) - ε) ((t₀ : ℝ) + ε) ⊆ J)
    (ν : (F.restrict hJI).ConjugateHeatFlow)
    (hfin : ∀ T, metricVariance
      (ν.probability T : Measure ((F.restrict hJI).Slice T)) (ν.probability T) ≠ ∞)
    (hsupport : (ν.probability ⟨t₀, h₀⟩ :
      Measure ((F.restrict hJI).Slice ⟨t₀, h₀⟩)).support = univ)
    (hG : ν.HasGaussianIntegralBoundAt ⟨t₀, h₀⟩) :
    F.IsTimeContinuousAt t₀ ↔
      ContinuousAt (fun t => (metricVariance
        (ν.probability t : Measure ((F.restrict hJI).Slice t))
        (ν.probability t)).toReal) ⟨t₀, h₀⟩ :=
  F.isTimeContinuousAt_iff_continuousAt_metricVariance_of_hasUniformVarianceTailsAt hF t₀
    hJI h₀ hε hnear ν hfin hsupport hG.hasUniformVarianceTailsAt

/-- Journal Remark 4.10, existential form: when some local full-support finite-variance
witness has uniformly integrable squared distances, condition (a) is equivalent to
condition (f) restricted to such witnesses. -/
theorem isTimeContinuousAt_iff_exists_variance_continuous_of_uniformTails
    (F : MetricFlow.{u} I) {H : ℝ≥0} (hF : F.IsHConcentrated H) (t₀ : I)
    (hW : ∃ (J : Set ℝ) (hJI : J ⊆ I) (h₀ : (t₀ : ℝ) ∈ J),
      (∃ ε : ℝ, 0 < ε ∧ I ∩ Ioo ((t₀ : ℝ) - ε) ((t₀ : ℝ) + ε) ⊆ J) ∧
      ∃ ν : (F.restrict hJI).ConjugateHeatFlow,
        (∀ T, metricVariance
          (ν.probability T : Measure ((F.restrict hJI).Slice T)) (ν.probability T) ≠ ∞) ∧
        (ν.probability ⟨t₀, h₀⟩ :
          Measure ((F.restrict hJI).Slice ⟨t₀, h₀⟩)).support = univ ∧
        ν.HasUniformVarianceTailsAt ⟨t₀, h₀⟩) :
    F.IsTimeContinuousAt t₀ ↔
      ∃ (J : Set ℝ) (hJI : J ⊆ I) (h₀ : (t₀ : ℝ) ∈ J),
        (∃ ε : ℝ, 0 < ε ∧ I ∩ Ioo ((t₀ : ℝ) - ε) ((t₀ : ℝ) + ε) ⊆ J) ∧
        ∃ ν : (F.restrict hJI).ConjugateHeatFlow,
          (∀ T, metricVariance
            (ν.probability T : Measure ((F.restrict hJI).Slice T)) (ν.probability T) ≠ ∞) ∧
          (ν.probability ⟨t₀, h₀⟩ :
            Measure ((F.restrict hJI).Slice ⟨t₀, h₀⟩)).support = univ ∧
          ν.HasUniformVarianceTailsAt ⟨t₀, h₀⟩ ∧
          ContinuousAt (fun t => (metricVariance
            (ν.probability t : Measure ((F.restrict hJI).Slice t))
            (ν.probability t)).toReal) ⟨t₀, h₀⟩ := by
  constructor
  · intro hc
    obtain ⟨J, hJI, h₀, hnear, ν, hfin, hs, hUI⟩ := hW
    exact ⟨J, hJI, h₀, hnear, ν, hfin, hs, hUI,
      hc.continuousAt_metricVariance_of_hasUniformVarianceTailsAt F hF t₀ hJI h₀ ν hfin hUI⟩
  · rintro ⟨J, hJI, h₀, ⟨ε, hε, hnear⟩, ν, hfin, hs, -, hv⟩
    exact F.isTimeContinuousAt_of_local_fullSupport_variance_continuous hF t₀ hJI h₀ hε hnear
      ν hfin hs hv

end Bamler.MetricFlow
