/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.SelfsimilarInnerSlab
import RicciFlow.Geometry.Metric.Family.TensorNormContinuity

/-! # The weighted Ricci energy with two backward-time factors -/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The full improved energy controls the actual squared Ricci norm with two
backward-time factors on every closed inner subband. The extra factor costs
at most T-s. The original selfsimilarity supplies the required carrier. -/
theorem IsAlmostSelfsimilar.weighted_ricci_sq_time_on_subband
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J}
    {K : KernelFunction M} {a b s d T δ ε r α Y : ℝ} {p : M}
    (h : IsAlmostSelfsimilar S K T δ r p) (hS : IsSolutionOn S)
    (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b)
    (hflow : Ioo a T ⊆ J.regular)
    (hε : ε ∈ Ioo (0 : ℝ) 1) (hsmall : δ ≤ ε / 2)
    (hα : α ∈ Icc (0 : ℝ) (1 / (5120 * ((Module.finrank ℝ E : ℝ) + 2))))
    (hanchor : -Y ≤ pointedNashEntropy S.base.metric K (T - r ^ 2) T p)
    (hsd : s ≤ d)
    (hband : Icc s d ⊆ Icc (splittingStart T ε r) (splittingEnd T ε r)) :
    let F := fun t => ∫ x, (T - t) ^ 2 *
      normSq0S (S.base.metric t) x 2 (metricRicciAt (S.base.metric t) x) *
      Real.exp (2 * α * kernelPotential S.base.metric K t T p x)
        ∂conjugateKernelMeasure S.base.metric K T p t
    IntegrableOn F (Icc s d) ∧ (∫ t in s..d, F t) ≤
      (T - s) * selfsimilarWeightedEnergyBound (Module.finrank ℝ E) Y ε := by
  let g := S.base.metric
  let f := fun t => kernelPotential g K t T p
  let q := fun t => normGradSqFun (g t) (f t)
  let R := fun t x => normSq0S (g t) x 2 (metricRicciAt (g t) x)
  let ν := fun t => conjugateKernelMeasure g K T p t
  let w := fun t x => Real.exp (2 * α * f t x)
  let Q := fun t x => (T - t) * normSq0S (g t) x 2 (metricRicciAt (g t) x) +
    (T - t) * normSq0S (g t) x 2 (hessTensorAt (g t) (f t) x) + q t x +
    (T - t) * (q t x) ^ 2 + (1 / (T - t)) * Real.exp (α * f t x) + 1 / (T - t)
  let G := fun t => ∫ x, Q t x * w t x ∂ν t
  let F := fun t => ∫ x, (T - t) ^ 2 * R t x * w t x ∂ν t
  let band := Icc (splittingStart T ε r) (splittingEnd T ε r)
  have hoδ := splitting_time_order (T := T) h.epsilon_pos h.epsilon_lt_one h.radius_pos
  have hK' := hK.restrict hg ha (hoδ.1.trans hoδ.2) hTb
  have hg' := hg.mono ha hTb
  obtain ⟨hGi, hGb⟩ := h.weighted_energy_integrable_and_le hS hK' hg' le_rfl le_rfl
    ((Ioo_subset_Ioo ha le_rfl).trans hflow) h.time_domain hε hsmall hα hanchor
  change IntegrableOn G band at hGi
  change (∫ t in band, G t) ≤ selfsimilarWeightedEnergyBound (Module.finrank ℝ E) Y ε at hGb
  have hδε : δ ≤ ε := by linarith only [hsmall, hε.1]
  have hstart : splittingStart T δ r ≤ splittingStart T ε r :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right (inv_anti₀ h.epsilon_pos hδε)
      (sq_nonneg r)) T
  have has := ha.trans (hstart.trans (hband (left_mem_Icc.mpr hsd)).1)
  have hdT := (hband (right_mem_Icc.mpr hsd)).2.trans_lt
    (splitting_time_order (T := T) hε.1 hε.2 h.radius_pos).2
  have htime : Icc s d ⊆ Icc a T := fun t ht => ⟨has.trans ht.1, ht.2.trans hdT.le⟩
  have hfc : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry f)
      (Icc s d ×ˢ univ) := (kernelPotential_contMDiffOn_earlier hK hTb p).mono
    (fun z hz => ⟨⟨has.trans hz.1.1, hz.1.2.trans_lt hdT⟩, hz.2⟩)
  have hδband : Icc s d ⊆ Icc (splittingStart T δ r) T := fun t ht =>
    ⟨hstart.trans (hband ht).1, ht.2.trans hdT.le⟩
  have hcarrier := hδband.trans h.time_domain
  have hRic : tensor0SFamilyContinuousOnSet 2 (Icc s d) (fun t x => metricRicciAt (g t) x) := by
    simpa only [SolutionOn.ricci, SolutionFamily.ricci_apply, SolutionFamily.ricciAt,
      SolutionOn.family] using hS.ricciCont.mono hcarrier
  have hRc : ContinuousOn (Function.uncurry R) (Icc s d ×ˢ univ) :=
    continuousOn_normSq0S_family g (fun t x => metricRicciAt (g t) x)
      (hS.smoothMetric.metricTensor_cont.mono hcarrier) hRic
  have hwc := Real.continuous_exp.comp_continuousOn (hfc.continuousOn.const_mul (2 * α))
  have hFc : ContinuousOn F (Icc s d) :=
    hK.continuousOn_conjugate_moving_integral hg (has.trans_lt (hsd.trans_lt hdT)) hTb p
      htime (fun t x => (T - t) ^ 2 * R t x * w t x)
      ((((continuousOn_const.sub continuousOn_fst).pow 2).mul hRc).mul hwc)
  have hQ (t : ℝ) (ht : t ∈ band) (x : M) : (T - t) * R t x ≤ Q t x := by
    have hτ : 0 ≤ T - t := sub_nonneg.mpr (ht.2.trans
      (splitting_time_order (T := T) hε.1 hε.2 h.radius_pos).2.le)
    have hq2 := mul_nonneg hτ (sq_nonneg (q t x))
    have hH := mul_nonneg hτ (normSq0S_nonneg (g t) x 2 (hessTensorAt (g t) (f t) x))
    have hq0 : 0 ≤ q t x := metric_inner_self_nonneg _ _ _
    have he := mul_nonneg (div_nonneg (by norm_num : (0 : ℝ) ≤ 1) hτ)
      (Real.exp_pos (α * f t x)).le
    dsimp only [Q, R]
    linarith only [hq2, hH, hq0, he, div_nonneg (by norm_num : (0 : ℝ) ≤ 1) hτ]
  have hG0 (t : ℝ) (ht : t ∈ band) : 0 ≤ G t := integral_nonneg (fun x =>
    mul_nonneg ((mul_nonneg (sub_nonneg.mpr (ht.2.trans
      (splitting_time_order (T := T) hε.1 hε.2 h.radius_pos).2.le))
        (normSq0S_nonneg _ _ _ _)).trans (hQ t ht x)) (Real.exp_pos _).le)
  have hτs : 0 ≤ T - s := sub_nonneg.mpr (hsd.trans hdT.le)
  have hp (t : ℝ) (ht : t ∈ Icc s d) : F t ≤ (T - s) * G t := by
    let : IsProbabilityMeasure (ν t) :=
      hK.isProbabilityMeasure_conjugate (has.trans ht.1) (ht.2.trans hdT.le) hTb p
    have hf := kernelPotential_contMDiff hK (has.trans ht.1) (ht.2.trans_lt hdT) hTb p
    have hqs : Continuous (q t) := (normGradSqFun_contMDiff (g t) hf).continuous
    have hws : Continuous (w t) := Real.continuous_exp.comp (hf.continuous.const_mul (2 * α))
    have hH : Continuous (fun x => normSq0S (g t) x 2 (hessTensorAt (g t) (f t) x)) :=
      (normSq_hessTensorAt_contMDiff (g t) hf).continuous
    have hR : Continuous (fun x => normSq0S (g t) x 2 (metricRicciAt (g t) x)) := by
      simpa only [metricRicci_apply] using
        (Tensor.RSTensor.normSq0S_smooth (g t) (metricRicci (g t))).continuous
    have hQs : Continuous (Q t) :=
      (((((hR.const_mul (T - t)).add (hH.const_mul (T - t))).add hqs).add
        ((hqs.pow 2).const_mul (T - t))).add
        ((Real.continuous_exp.comp (hf.continuous.const_mul α)).const_mul (1 / (T - t)))).add
          continuous_const
    have hi {v : M → ℝ} (hv : Continuous v) : Integrable v (ν t) :=
      hv.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    dsimp only [F, G]
    rw [← integral_const_mul]
    apply integral_mono (hi ((hR.const_mul ((T - t) ^ 2)).mul hws))
      ((hi (hQs.mul hws)).const_mul ((T - s)))
    intro x
    have hτ : 0 ≤ T - t := sub_nonneg.mpr (ht.2.trans hdT.le)
    have h₁ := mul_le_mul_of_nonneg_right (sub_le_sub_left ht.1 T)
      (mul_nonneg hτ (normSq0S_nonneg (g t) x 2 (metricRicciAt (g t) x)))
    have h₂ := mul_le_mul_of_nonneg_left (hQ t (hband ht) x) hτs
    have hh : (T - t) ^ 2 * R t x ≤ (T - s) * Q t x := by
      change (T - t) * ((T - t) * R t x) ≤ (T - s) * ((T - t) * R t x) at h₁
      nlinarith only [h₁, h₂]
    change (T - t) ^ 2 * R t x * w t x ≤ (T - s) * (Q t x * w t x)
    simpa only [mul_assoc] using
      mul_le_mul_of_nonneg_right hh (show 0 ≤ w t x from (Real.exp_pos _).le)
  have hi := hFc.integrableOn_Icc (μ := volume)
  have hsub : (∫ t in Icc s d, G t) ≤ ∫ t in band, G t := by
    apply setIntegral_mono_set hGi
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      exact hG0 t ht
    · exact Eventually.of_forall hband
  refine ⟨hi, ?_⟩
  rw [intervalIntegral.integral_of_le hsd, ← integral_Icc_eq_integral_Ioc]
  calc
    _ ≤ ∫ t in Icc s d, (T - s) * G t := by
      apply integral_mono_ae hi ((hGi.mono_set hband).const_mul _)
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      exact hp t ht
    _ = (T - s) * ∫ t in Icc s d, G t := integral_const_mul _ _
    _ ≤ (T - s) * ∫ t in band, G t := mul_le_mul_of_nonneg_left hsub hτs
    _ ≤ _ := mul_le_mul_of_nonneg_left hGb hτs

end RicciFlow.Bamler.Structure
