/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.SplittingWeightedMeasureComparison
import RicciFlow.Bamler.Structure.TwoPoleInnerBand
import RicciFlow.Bamler.Structure.WeightedBracketEnergy
import RicciFlow.Bamler.Entropy.KernelPotentialDifferenceHeat
import RicciFlow.Geometry.Operator.Hessian.Affine
import RicciFlow.Geometry.Flow.RicciFlow.TimeDerivativeFromResidual
import RicciFlow.MeasureTheory.Integral.WeightedComparisonConstant

/-! # A uniform doubled-base-weight potential-difference budget -/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff ENNReal
namespace RicciFlow.Bamler.Structure
universe u v w
private local instance {X : Type w} [TopologicalSpace X] : MeasurableSpace X := borel X
private local instance {X : Type w} [TopologicalSpace X] : BorelSpace X := ⟨rfl⟩

/-- Original two-pole data give one positive weighted-budget bound before all geometry. -/
theorem exists_kernelPotentialDifference_weighted_budget_bound
    (n : ℕ) (hn : 0 < n) (Y D θ L : ℝ)
    (hθ : θ ∈ Ioc (0 : ℝ) 1) (hlength : θ ≤ L) :
    let α₀ : ℝ := 1 / (5120 * ((n : ℝ) + 2))
    let κ := splittingWeightedComparisonGap n (α₀ / 2) α₀
    let η := twoPoleInnerBand θ L 1
    ∃ B : ℝ, 0 < B ∧
      ∀ {E : Type u} {H : Type v} {M : Type w}
      [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
      [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
      [T2Space M] [CompactSpace M] [ConnectedSpace M] (hdim : Module.finrank ℝ E = n),
      letI : NeZero (Module.finrank ℝ E) := ⟨by rw [hdim]; exact Nat.ne_of_gt hn⟩
      ∀ {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J)
        {K : KernelFunction M} {a b T U δ α : ℝ} {p q : M}
        (h : IsAlmostSelfsimilar S K T δ 1 p)
        (_hsecond : IsAlmostSelfsimilar S K U δ 1 q)
        (_hS : IsSolutionOn S)
        (hK : IsEvolvingHeatKernel S.base.metric a b K)
        (_hg : MetricFamilyLocallySmoothOn S.base.metric a b)
        (_hflow : Ioo a b ⊆ J.regular) (_hcarrier : Icc a b ⊆ J.carrier)
        (ha : a ≤ splittingStart T δ 1) (hTb : T ≤ b) (hUb : U ≤ b)
        (horder : T ≤ U) (_hgap : U - T ≤ κ * θ)
        (hsmall : δ ≤ min
          (splittingWeightedComparisonThreshold n Y D θ L (α₀ / 2) α₀) (η / 2))
        (_hα : α ∈ Icc (0 : ℝ) (α₀ / 4))
        (_hanchor : -Y ≤ pointedNashEntropy S.base.metric K (T - 1) T p)
        (_hanchorU : -Y ≤ pointedNashEntropy S.base.metric K (U - 1) U q),
      let hav : a ≤ T - 10 := by
        have hδ10 : δ ≤ 1 / 10 := (hsmall.trans (min_le_left _ _)).trans
          ((min_le_right _ _).trans (min_le_left _ _))
        have hinv := inv_anti₀ h.epsilon_pos hδ10
        norm_num at hinv
        have hh : a ≤ T - δ⁻¹ := by
          simpa only [splittingStart, one_pow, mul_one] using ha
        linarith only [hh, hinv]
      let haw : a ≤ T - 1 := hav.trans (by linarith)
      let hwT : T - 1 ≤ T := by linarith
      let hvT : T - 10 ≤ T := by linarith
      (riemannianWassersteinOne (S.base.metric (T - 1))
        (conjugateKernelProbability S.base.metric K hK haw hwT hTb p)
        (conjugateKernelProbability S.base.metric K hK hav hvT hTb p)).toReal ≤ D →
      (riemannianWassersteinOne (S.base.metric (T - 1))
        (conjugateKernelProbability S.base.metric K hK haw (hwT.trans horder) hUb q)
        (conjugateKernelProbability S.base.metric K hK hav hvT hTb p)).toReal ≤ D →
      let u := kernelPotentialDifference S.base.metric K T U 1 p q
      let F := fun t => ∫ x,
        ((Real.sqrt (T - t))⁻¹ * |deriv (fun z => u z x) t| +
          normSq0S (S.base.metric t) x 2 (hessTensorAt (S.base.metric t) (u t) x)) *
            Real.exp (2 * α * kernelPotential S.base.metric K t T p x)
              ∂conjugateKernelMeasure S.base.metric K T p t
      IntegrableOn F (Icc (T - L) (T - θ)) ∧
        (∫ t in (T - L)..(T - θ), F t) ≤ B := by
  let α₀ : ℝ := 1 / (5120 * ((n : ℝ) + 2))
  let η := twoPoleInnerBand θ L 1
  let C := splittingWeightedComparisonBound n Y D θ (α₀ / 2) α₀
  let En := selfsimilarWeightedEnergyBound n Y η
  let Vn := weightedBracketSecondMomentBound n Y η
  let Hn := 2 * (C * (L + 1) + L) * En
  let Qn := 2 * (C + 1) * Vn
  let Mn := (L - θ) * Real.exp ((n : ℝ) + 1)
  let P := weightedPotentialLowerConstant n (Y + 1)
  let Z := Real.exp ((α₀ / 2) * P)
  let B₀ := (Real.sqrt θ)⁻¹ * (Mn + Qn + (n : ℝ) * Hn) + Hn
  refine ⟨1 + |Z * B₀|, by positivity, ?_⟩
  intro E H M _ _ _ _ I _ _ _ _ _ _ _ hdim
  subst n
  let : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt hn⟩
  dsimp only
  intro J S K a b T U δ α p q h hsecond hS hK hg hflow hcarrier
    ha hTb hUb horder hgap hsmall hα hanchor hanchorU hD0 hDU
  let g := S.base.metric
  let s := T - L
  let d := T - θ
  let band := Icc s d
  have hsd : s ≤ d := sub_le_sub_left hlength T
  rcases hsd.eq_or_lt with heq | hsd'
  · change T - L = T - θ at heq
    simp only [← heq, Icc_self, intervalIntegral.integral_same]
    exact ⟨integrableOn_singleton
      (hx := by rw [Real.volume_singleton]; exact ENNReal.zero_lt_top), by positivity⟩
  have hδcmp : δ ≤ splittingWeightedComparisonThreshold (Module.finrank ℝ E)
      Y D θ L (α₀ / 2) α₀ := hsmall.trans (min_le_left _ _)
  have hδη : δ ≤ η / 2 := hsmall.trans (min_le_right _ _)
  have hη := twoPoleInnerBand_spec hθ.1 L (1 : ℝ)
  have hδε : δ ≤ η := hδη.trans (by linarith only [hη.1.1])
  have hα₀ : 0 < α₀ := by dsimp only [α₀]; positivity
  have hα₀one : α₀ < 1 := by
    dsimp only [α₀]
    apply (div_lt_iff₀ (by positivity)).mpr
    nlinarith only [show (0 : ℝ) ≤ Module.finrank ℝ E from Nat.cast_nonneg _]
  have hα₀half : α₀ ≤ 1 / 2 := by
    dsimp only [α₀]
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [show (0 : ℝ) ≤ Module.finrank ℝ E from Nat.cast_nonneg _]
  have hgap1 : U - T ≤ 1 := by
    have hk := (splittingWeightedComparisonGap_spec (Module.finrank ℝ E)
      (α₀ / 2) α₀).2.1
    have hm := mul_le_mul_of_nonneg_right hk hθ.1.le
    linarith only [hgap, hm, hθ.2]
  have hbands := two_pole_long_band_subset_inner_bands (L := L) hθ.1 horder hgap1
  have hstart : splittingStart T δ 1 ≤ splittingStart T η 1 :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right (inv_anti₀ h.epsilon_pos hδε)
      (sq_nonneg (1 : ℝ))) T
  have has : a ≤ s := ha.trans (hstart.trans (hbands.1 (left_mem_Icc.mpr hsd)).1)
  have hdT : d < T := sub_lt_self T hθ.1
  have hdU : d < U := hdT.trans_le horder
  have htime : band ⊆ Icc a T := fun t ht => ⟨has.trans ht.1, ht.2.trans hdT.le⟩
  have hbc : band ⊆ J.carrier := fun t ht =>
    hcarrier ⟨has.trans ht.1, (ht.2.trans hdT.le).trans hTb⟩
  have hL : 0 < L := hθ.1.trans_le hlength
  have hC : 0 ≤ C := (splittingWeightedComparisonBound_pos _ _ _ _ _ _).le
  have hEn : 0 ≤ En := selfsimilarWeightedEnergyBound_nonneg _ _ _
  have hP : 0 ≤ P := le_max_left _ _
  have hZ : 0 ≤ Z := (Real.exp_pos _).le
  have hmeasure := h.weighted_kernel_comparison_of_source_transport (η₁ := α₀ / 2) h hS hK hg hflow
    hcarrier ha hTb hTb hUb hθ (by linarith only [hα₀]) hα₀one le_rfl horder
    (by simpa only [sub_self] using (mul_nonneg
      (splittingWeightedComparisonGap_spec (Module.finrank ℝ E) (α₀ / 2) α₀).1.le hθ.1.le))
    hgap hδcmp hanchor hanchor hD0 hD0 hDU
  let ν := fun t => conjugateKernelMeasure g K T p t
  let μ := fun t => conjugateKernelMeasure g K U q t
  let f := fun t => kernelPotential g K t T p
  let fU := fun t => kernelPotential g K t U q
  let w := fun t x => Real.exp ((α₀ / 2) * f t x)
  let wU := fun t x => Real.exp (α₀ * fU t x)
  let u := kernelPotentialDifference g K T U 1 p q
  have hfc : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry f)
      (band ×ˢ univ) := (kernelPotential_contMDiffOn_earlier hK hTb p).mono
    (fun z hz => ⟨⟨has.trans hz.1.1, hz.1.2.trans_lt hdT⟩, hz.2⟩)
  have hfUc : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry fU)
      (band ×ˢ univ) := (kernelPotential_contMDiffOn_earlier hK hUb q).mono
    (fun z hz => ⟨⟨has.trans hz.1.1, hz.1.2.trans_lt hdU⟩, hz.2⟩)
  have hwc : ContinuousOn (Function.uncurry w) (band ×ˢ univ) :=
    Real.continuous_exp.comp_continuousOn (hfc.continuousOn.const_mul (α₀ / 2))
  have hwUc : ContinuousOn (Function.uncurry wU) (band ×ˢ univ) :=
    Real.continuous_exp.comp_continuousOn (hfUc.continuousOn.const_mul α₀)
  have hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u)
      (band ×ˢ univ) := (kernelPotentialDifference_contMDiffOn hK hTb hUb 1 p q).mono
    (fun z hz => ⟨⟨has.trans hz.1.1, lt_min (hz.1.2.trans_lt hdT)
      (hz.1.2.trans_lt hdU)⟩, hz.2⟩)
  have hmetric := hg.contMDiffOn.mono
    (prod_mono (htime.trans (Icc_subset_Icc le_rfl hTb)) Subset.rfl)
  have hc (v : ℝ → M → ℝ)
      (hv : ContinuousOn (Function.uncurry v) (band ×ˢ univ)) :
      ContinuousOn (fun t => ∫ x, v t x ∂ν t) band :=
    hK.continuousOn_conjugate_moving_integral hg (has.trans_lt (hsd'.trans hdT)) hTb p
      htime v hv
  have hcU (v : ℝ → M → ℝ)
      (hv : ContinuousOn (Function.uncurry v) (band ×ˢ univ)) :
      ContinuousOn (fun t => ∫ x, v t x ∂μ t) band :=
    hK.continuousOn_conjugate_moving_integral hg (has.trans_lt (hsd'.trans hdU)) hUb q
      (fun t ht => ⟨has.trans ht.1, ht.2.trans hdU.le⟩) v hv
  have hi (v : ℝ → M → ℝ)
      (hv : ContinuousOn (Function.uncurry v) (band ×ˢ univ)) :
      IntervalIntegrable (fun t => ∫ x, v t x ∂ν t) volume s d :=
    ContinuousOn.intervalIntegrable (by simpa only [uIcc_of_le hsd] using hc v hv)
  have hsi (t : ℝ) (ht : t ∈ band) (v : M → ℝ) (hv : Continuous v) :
      Integrable v (ν t) := by
    let : IsProbabilityMeasure (ν t) :=
      hK.isProbabilityMeasure_conjugate (has.trans ht.1) (ht.2.trans hdT.le) hTb p
    exact hv.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have transfer (v : ℝ → M → ℝ)
      (hv : ContinuousOn (Function.uncurry v) (band ×ˢ univ))
      (hv0 : ∀ t ∈ band, ∀ x, 0 ≤ v t x) :
      (∫ t in s..d, ∫ x, v t x * w t x ∂ν t) ≤
        C * ∫ t in s..d, ∫ x, v t x * wU t x ∂μ t := by
    have hright := hcU (fun t x => v t x * wU t x) (hv.mul hwUc)
    have hh := intervalIntegral.integral_mono_on hsd (hi (fun t x => v t x * w t x) (hv.mul hwc))
      ((ContinuousOn.intervalIntegrable
        (by simpa only [uIcc_of_le hsd] using hright)).const_mul C) (fun t ht => by
        let : IsProbabilityMeasure (μ t) := hK.isProbabilityMeasure_conjugate
          (has.trans ht.1) (ht.2.trans hdU.le) hUb q
        have hvs := continuousOn_univ.mp (hv.uncurry_left t ht)
        have hws := continuousOn_univ.mp (hwUc.uncurry_left t ht)
        have hbase := continuousOn_univ.mp (hwc.uncurry_left t ht)
        have htr := integrable_and_integral_le_of_le_smul_withDensity hC hws.measurable
          (fun x => (Real.exp_pos _).le) (hv0 t ht) (hmeasure t ht)
          ((hws.mul hvs).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        rw [integral_withDensity_eq_integral_toReal_smul hbase.measurable.ennreal_ofReal
          (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))] at htr
        simpa only [w, ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, mul_comm]
          using htr.2)
    simpa only [intervalIntegral.integral_const_mul] using hh
  let Hess := fun (v : ℝ → M → ℝ) t x => normSq0S (g t) x 2 (hessTensorAt (g t) (v t) x)
  have hHc (v : ℝ → M → ℝ)
      (hv : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry v) (band ×ˢ univ)) :
      ContinuousOn (Function.uncurry (Hess v)) (band ×ˢ univ) :=
    hessTensorAt_normSq_family_continuousOn g (uniqueDiffOn_Icc hsd') hmetric
      (hS.smoothMetric.metricTensor_cont.mono hbc) v hv
  have own_hessian (W : ℝ) (z : M) (hWb : W ≤ b) (hdW : d < W)
      (hW : IsAlmostSelfsimilar S K W δ 1 z)
      (haW : a ≤ splittingStart W δ 1)
      (hbandW : band ⊆ Icc (splittingStart W η 1) (splittingEnd W η 1))
      (hNW : -Y ≤ pointedNashEntropy g K (W - 1) W z)
      (e : ℝ) (he : e / 2 ∈ Icc (0 : ℝ) α₀) :
      (∫ t in s..d, ∫ x, (W - t) ^ 2 *
        Hess (fun t => kernelPotential g K t W z) t x *
          Real.exp (e * kernelPotential g K t W z x)
            ∂conjugateKernelMeasure g K W z t) ≤ (W - s) * En := by
    let fw := fun t => kernelPotential g K t W z
    let qw := fun t => normGradSqFun (g t) (fw t)
    let ww := fun t x => Real.exp (e * fw t x)
    let μw := fun t => conjugateKernelMeasure g K W z t
    let R := fun t x => normSq0S (g t) x 2 (metricRicciAt (g t) x)
    let G := fun t x => ((W - t) * R t x + (W - t) * Hess fw t x + qw t x +
      (W - t) * (qw t x) ^ 2 + (1 / (W - t)) * Real.exp ((e / 2) * fw t x) + 1 / (W - t)) *
        ww t x
    obtain ⟨hGi, hGb⟩ := hW.weighted_energy_integrable_and_le hS hK hg haW hWb
      (fun t ht => hflow ⟨ht.1, ht.2.trans_le hWb⟩)
      (fun t ht => hcarrier ⟨ht.1, ht.2.trans hWb⟩) hη.1 hδη he
      (by simpa only [SolutionOn.family_metric, one_pow] using hNW)
    simp only [show (2 : ℝ) * (e / 2) = e by ring, SolutionOn.family_metric] at hGi hGb
    change IntegrableOn (fun t => ∫ x, G t x ∂μw t)
      (Icc (splittingStart W η 1) (splittingEnd W η 1)) at hGi
    change (∫ t in Icc (splittingStart W η 1) (splittingEnd W η 1),
      ∫ x, G t x ∂μw t) ≤ En at hGb
    have hfWc : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry fw)
        (band ×ˢ univ) := (kernelPotential_contMDiffOn_earlier hK hWb z).mono
      (fun z hz => ⟨⟨has.trans hz.1.1, hz.1.2.trans_lt hdW⟩, hz.2⟩)
    have hHwc : ContinuousOn (Function.uncurry (Hess fw)) (band ×ˢ univ) := hHc fw hfWc
    have hwwc : ContinuousOn (Function.uncurry ww) (band ×ˢ univ) :=
      Real.continuous_exp.comp_continuousOn (hfWc.continuousOn.const_mul e)
    have hFc : ContinuousOn (fun t => ∫ x,
        (W - t) ^ 2 * Hess fw t x * ww t x ∂μw t) band :=
      hK.continuousOn_conjugate_moving_integral hg
      (has.trans_lt (hsd'.trans hdW)) hWb z
      (fun t ht => ⟨has.trans ht.1, ht.2.trans hdW.le⟩)
      (fun t x => (W - t) ^ 2 * Hess fw t x * ww t x)
      ((((continuousOn_const.sub continuousOn_fst).pow 2).mul hHwc).mul hwwc)
    have hpoint (t : ℝ) (ht : t ∈ band) :
        (∫ x, (W - t) ^ 2 * Hess fw t x * ww t x ∂μw t) ≤
          (W - s) * ∫ x, G t x ∂μw t := by
      let : IsProbabilityMeasure (μw t) := hK.isProbabilityMeasure_conjugate
        (has.trans ht.1) (ht.2.trans hdW.le) hWb z
      have hf := kernelPotential_contMDiff hK (has.trans ht.1) (ht.2.trans_lt hdW) hWb z
      have hH := (normSq_hessTensorAt_contMDiff (g t) hf).continuous
      have hq := (normGradSqFun_contMDiff (g t) hf).continuous
      have hw := Real.continuous_exp.comp (hf.continuous.const_mul e)
      have hR : Continuous (R t) := by
        simpa only [metricRicci_apply] using
          (Tensor.RSTensor.normSq0S_smooth (g t) (metricRicci (g t))).continuous
      have hGc : Continuous (G t) :=
        ((((((hR.const_mul (W - t)).add (hH.const_mul (W - t))).add hq).add
          ((hq.pow 2).const_mul (W - t))).add
          ((Real.continuous_exp.comp (hf.continuous.const_mul (e / 2))).const_mul
            (1 / (W - t)))).add continuous_const).mul hw
      have hGint : Integrable (G t) (μw t) :=
        hGc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      rw [← integral_const_mul]
      apply integral_mono
        (((hH.const_mul ((W - t) ^ 2)).mul hw).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)) (hGint.const_mul _)
      intro x
      have hτ : 0 ≤ W - t := sub_nonneg.mpr (ht.2.trans hdW.le)
      have hH0 := normSq0S_nonneg (g t) x 2 (hessTensorAt (g t) (fw t) x)
      have hR0 := normSq0S_nonneg (g t) x 2 (metricRicciAt (g t) x)
      have hq0 : 0 ≤ qw t x := metric_inner_self_nonneg _ _ _
      have hrest : (W - t) * Hess fw t x ≤
          (W - t) * R t x + (W - t) * Hess fw t x + qw t x +
          (W - t) * (qw t x) ^ 2 + (1 / (W - t)) * Real.exp ((e / 2) * fw t x) +
          1 / (W - t) := by
        have h1 := mul_nonneg hτ hR0
        have h2 := mul_nonneg hτ (sq_nonneg (qw t x))
        have h3 := mul_nonneg (one_div_nonneg.mpr hτ) (Real.exp_pos ((e / 2) * fw t x)).le
        have h4 := one_div_nonneg.mpr hτ
        change 0 ≤ (W - t) * R t x at h1
        linarith only [h1, h2, h3, h4, hq0]
      have hh := mul_le_mul_of_nonneg_left hrest (sub_nonneg.mpr (hsd.trans hdW.le))
      have htau := mul_le_mul_of_nonneg_right (sub_le_sub_left ht.1 W)
        (mul_nonneg hτ hH0)
      have hp : (W - t) ^ 2 * Hess fw t x ≤ (W - s) *
          ((W - t) * R t x + (W - t) * Hess fw t x + qw t x +
          (W - t) * (qw t x) ^ 2 + (1 / (W - t)) * Real.exp ((e / 2) * fw t x) +
          1 / (W - t)) := by nlinarith only [hh, htau]
      change (W - t) ^ 2 * Hess fw t x * ww t x ≤ (W - s) * G t x
      simpa only [G, ww, mul_assoc] using
        mul_le_mul_of_nonneg_right hp (Real.exp_pos (e * fw t x)).le
    have hG0 (t : ℝ) (ht : t ∈ Icc (splittingStart W η 1) (splittingEnd W η 1)) :
        0 ≤ ∫ x, G t x ∂μw t := by
      apply integral_nonneg
      intro x
      have hτ : 0 ≤ W - t := sub_nonneg.mpr (ht.2.trans
        (splitting_time_order (T := W) hη.1.1 hη.1.2 zero_lt_one).2.le)
      have hR0 := normSq0S_nonneg (g t) x 2 (metricRicciAt (g t) x)
      have hH0 := normSq0S_nonneg (g t) x 2 (hessTensorAt (g t) (fw t) x)
      have hq0 : 0 ≤ qw t x := metric_inner_self_nonneg _ _ _
      dsimp only [G, R, Hess, ww]
      positivity
    have hsub : (∫ t in band, ∫ x, G t x ∂μw t) ≤ En :=
      (setIntegral_mono_set hGi
        (by filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht; exact hG0 t ht)
        (Eventually.of_forall hbandW)).trans hGb
    have hle := integral_mono_ae hFc.integrableOn_Icc
      ((hGi.mono_set hbandW).const_mul (W - s))
      (by filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht; exact hpoint t ht)
    rw [integral_const_mul] at hle
    rw [intervalIntegral.integral_of_le hsd, ← integral_Icc_eq_integral_Ioc]
    exact hle.trans (mul_le_mul_of_nonneg_left hsub (sub_nonneg.mpr (hsd.trans hdW.le)))
  have haU : a ≤ splittingStart U δ 1 := ha.trans (sub_le_sub_right horder _)
  have heU : α₀ / 2 ∈ Icc (0 : ℝ) α₀ := ⟨by positivity, by linarith only [hα₀]⟩
  have heT : (α₀ / 2) / 2 ∈ Icc (0 : ℝ) α₀ := ⟨by positivity, by linarith only [hα₀]⟩
  have hHU := own_hessian U q hUb hdU hsecond haU hbands.2 hanchorU α₀ heU
  have hHT := own_hessian T p hTb hdT h ha hbands.1 hanchor (α₀ / 2) heT
  let XU := fun t x => (U - t) ^ 2 * Hess fU t x
  let XT := fun t x => (T - t) ^ 2 * Hess f t x
  have hXUc : ContinuousOn (Function.uncurry XU) (band ×ˢ univ) :=
    ((continuousOn_const.sub continuousOn_fst).pow 2).mul (hHc fU hfUc)
  have hXTc : ContinuousOn (Function.uncurry XT) (band ×ˢ univ) :=
    ((continuousOn_const.sub continuousOn_fst).pow 2).mul (hHc f hfc)
  have hXU := (transfer XU hXUc (fun _ _ x =>
    mul_nonneg (sq_nonneg _) (normSq0S_nonneg _ x _ _))).trans
      (mul_le_mul_of_nonneg_left hHU hC)
  have hHpoint (t : ℝ) (ht : t ∈ band) (x : M) : Hess u t x ≤ 2 * (XU t x + XT t x) := by
    have hfU := kernelPotential_contMDiff hK (has.trans ht.1) (ht.2.trans_lt hdU) hUb q
    have hfT := kernelPotential_contMDiff hK (has.trans ht.1) (ht.2.trans_lt hdT) hTb p
    have he := hessTensorAt_affine_combination (g t) hfU hfT (U - t) (-(T - t))
      (-((pointedNashEntropy g K (U - 1 ^ 2) U q -
        pointedNashEntropy g K (T - 1 ^ 2) T p) * (T - t))) x
    have hu' : u t = fun y => (U - t) * fU t y + (-(T - t)) * f t y +
        (-((pointedNashEntropy g K (U - 1 ^ 2) U q -
          pointedNashEntropy g K (T - 1 ^ 2) T p) * (T - t))) := by
      funext y; dsimp only [u, kernelPotentialDifference, fU, f]; ring
    dsimp only [Hess]
    rw [hu', he]
    have hh := normSq0S_add_le (g t) x 2
      ((U - t) • hessTensorAt (g t) (fU t) x)
      ((-(T - t)) • hessTensorAt (g t) (f t) x)
    simp only [normSq0S_smul, neg_sq] at hh
    simpa only [XU, XT, Hess, mul_add] using hh
  have hHb := moving_integral_le_const_mul_add hK hg has hsd hdT hTb p
    (fun t x => Hess u t x * w t x) (fun t x => XU t x * w t x)
    (fun t x => XT t x * w t x) ((hHc u hu).mul hwc) (hXUc.mul hwc) (hXTc.mul hwc) 2
    (fun t ht x => by
      simpa only [add_mul, mul_assoc] using
        mul_le_mul_of_nonneg_right (hHpoint t ht x) (Real.exp_pos _).le)
  have hHbound : (∫ t in s..d, ∫ x, Hess u t x * w t x ∂ν t) ≤ Hn := by
    have hh := hHb.trans (mul_le_mul_of_nonneg_left (add_le_add hXU hHT) (by norm_num))
    have hUs : U - s ≤ L + 1 := by dsimp only [s]; linarith only [hgap1]
    have htau := mul_le_mul_of_nonneg_right hUs hEn
    have hCtau := mul_le_mul_of_nonneg_left htau hC
    dsimp only [Hn]
    dsimp only [s] at hh
    nlinarith only [hh, hCtau]
  let V := fun t x => perelmanDifferentialBracket (g t) (U - t) (fU t) x -
    pointedNashEntropy g K (U - 1) U q
  let W := fun t x => perelmanDifferentialBracket (g t) (T - t) (f t) x -
    pointedNashEntropy g K (T - 1) T p
  have hVc : ContinuousOn (Function.uncurry V) (band ×ˢ univ) :=
    (kernelPotential_bracket_contMDiffOn_closed_band hK hg has hdU hUb q).continuousOn.sub
      continuousOn_const
  have hWc : ContinuousOn (Function.uncurry W) (band ×ˢ univ) :=
    (kernelPotential_bracket_contMDiffOn_closed_band hK hg has hdT hTb p).continuousOn.sub
      continuousOn_const
  have hVU := (hsecond.weighted_bracket_sq_integrable_and_le_on
    (ε := η) (α := α₀ / 2) hS hK hg haU hUb
    (fun t ht => hflow ⟨ht.1, ht.2.trans_le hUb⟩)
    (fun t ht => hcarrier ⟨ht.1, ht.2.trans hUb⟩) hη.1 hδη heU
    (by simpa only [SolutionOn.family_metric, one_pow] using hanchorU) hsd hbands.2).2
  have hWT := (h.weighted_bracket_sq_integrable_and_le_on
    (ε := η) (α := (α₀ / 2) / 2) hS hK hg ha hTb
    (fun t ht => hflow ⟨ht.1, ht.2.trans_le hTb⟩)
    (fun t ht => hcarrier ⟨ht.1, ht.2.trans hTb⟩) hη.1 hδη heT
    (by simpa only [SolutionOn.family_metric, one_pow] using hanchor) hsd hbands.1).2
  simp only [SolutionOn.family_metric, one_pow, one_mul,
    show (2 : ℝ) * (α₀ / 2) = α₀ by ring] at hVU
  simp only [SolutionOn.family_metric, one_pow, one_mul,
    show (2 : ℝ) * ((α₀ / 2) / 2) = α₀ / 2 by ring] at hWT
  have hVb := (transfer (fun t x => (V t x) ^ 2)
    (by
      convert hVc.pow 2 using 1
      funext z
      rfl)
    (fun _ _ _ => sq_nonneg _)).trans (mul_le_mul_of_nonneg_left hVU hC)
  let R := fun t x => (-V t x + W t x) ^ 2
  have hRc : ContinuousOn (Function.uncurry R) (band ×ˢ univ) := (hVc.neg.add hWc).pow 2
  have hRb := moving_integral_le_const_mul_add hK hg has hsd hdT hTb p
    (fun t x => R t x * w t x) (fun t x => (V t x) ^ 2 * w t x)
    (fun t x => (W t x) ^ 2 * w t x) (hRc.mul hwc)
    (by
      convert (hVc.pow 2).mul hwc using 1
      funext z
      rfl)
    (by
      convert (hWc.pow 2).mul hwc using 1
      funext z
      rfl) 2
    (fun t _ x => by
      have hh := add_sq_le (a := -V t x) (b := W t x)
      simpa only [neg_sq, add_mul, mul_assoc, R] using
        mul_le_mul_of_nonneg_right hh (Real.exp_pos ((α₀ / 2) * f t x)).le)
  have hRbound : (∫ t in s..d, ∫ x, R t x * w t x ∂ν t) ≤ Qn := by
    have hh := hRb.trans (mul_le_mul_of_nonneg_left (add_le_add hVb hWT) (by norm_num))
    dsimp only [Qn, Vn]
    nlinarith only [hh]
  have hMbound : (∫ t in s..d, ∫ x, w t x ∂ν t) ≤ Mn := by
    have hh := intervalIntegral.integral_mono_on hsd (hi w hwc)
      (intervalIntegrable_const (c := Real.exp ((Module.finrank ℝ E : ℝ) + 1)))
      (fun t ht => h.integral_exp_potential_le hS hK hg ha hTb
        (fun r hr => hflow ⟨hr.1, hr.2.trans_le hTb⟩) hδε
        ⟨by positivity, (by linarith only [hα₀half, hα₀])⟩ (hbands.1 ht))
    simpa only [intervalIntegral.integral_const, smul_eq_mul, s, d,
      show T - θ - (T - L) = L - θ by ring, Mn, SolutionOn.family_metric] using hh
  let du := fun t x => derivWithin (fun r => u r x) band t
  let F := fun t x => (Real.sqrt (T - t))⁻¹ * |du t x| + Hess u t x
  have hduc : ContinuousOn (Function.uncurry du) (band ×ˢ univ) :=
    (hu.derivWithin_fst (uniqueDiffOn_Icc hsd') (m := ∞) (by simp)).continuousOn
  have hrootc : ContinuousOn (fun z : ℝ × M => (Real.sqrt (T - z.1))⁻¹)
      (band ×ˢ univ) := (continuousOn_const.sub continuousOn_fst).sqrt.inv₀
    (fun z hz => ne_of_gt (Real.sqrt_pos.mpr (sub_pos.mpr (hz.1.2.trans_lt hdT))))
  have hFc : ContinuousOn (Function.uncurry F) (band ×ˢ univ) :=
    (hrootc.mul hduc.abs).add (hHc u hu)
  have hF0 (t : ℝ) (x : M) : 0 ≤ F t x :=
    add_nonneg (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (abs_nonneg _))
      (normSq0S_nonneg _ _ _ _)
  let k := (Real.sqrt θ)⁻¹
  have hk : 0 ≤ k := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hpoint (t : ℝ) (ht : t ∈ Ioo s d) (x : M) :
      F t x ≤ k * (1 + R t x + (Module.finrank ℝ E : ℝ) * Hess u t x) + Hess u t x := by
    have ht' : t ∈ band := ⟨ht.1.le, ht.2.le⟩
    have hder : du t x = deriv (fun r => u r x) t :=
      derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)
    have hres := kernelPotentialDifference_heat_eq_centered_brackets S hS hK hg hflow
      ⟨has.trans_lt ht.1, lt_min (ht.2.trans hdT) (ht.2.trans hdU)⟩ hTb hUb 1 p q x
    simp only [SolutionOn.family_metric, one_pow] at hres
    have hut : ContMDiff I 𝓘(ℝ) ∞ (u t) :=
      hu.comp_contMDiff (contMDiff_const.prodMk contMDiff_id) (fun _ => ⟨ht', mem_univ _⟩)
    have htrace := laplacian_sq_le_dim_mul_normSq_hessTensorAt (g t) hut x
    have hsq := add_sq_le (a := -V t x + W t x)
      (b := laplacian (LeviCivita (g t)) (g t) (u t) x)
    have he : du t x = (-V t x + W t x) +
        laplacian (LeviCivita (g t)) (g t) (u t) x := by
      rw [hder]
      linarith only [hres]
    have habs : |du t x| ≤ 1 + R t x + (Module.finrank ℝ E : ℝ) * Hess u t x := by
      rw [← he] at hsq
      have h := sq_nonneg (|du t x| - 1)
      have heq := sq_abs (du t x)
      dsimp only [R, Hess] at *
      nlinarith only [h, heq, hsq, htrace]
    have hτ : θ ≤ T - t := by dsimp only [d] at ht; linarith only [ht.2]
    have hinv : (Real.sqrt (T - t))⁻¹ ≤ k :=
      inv_anti₀ (Real.sqrt_pos.mpr hθ.1) (Real.sqrt_le_sqrt hτ)
    exact add_le_add ((mul_le_mul_of_nonneg_right hinv (abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_left habs hk)) le_rfl
  have hFbound : (∫ t in s..d, ∫ x, F t x * w t x ∂ν t) ≤ B₀ := by
    let A := fun t => ∫ x, w t x ∂ν t
    let RR := fun t => ∫ x, R t x * w t x ∂ν t
    let HH := fun t => ∫ x, Hess u t x * w t x ∂ν t
    have hAi := hi w hwc
    have hRi := hi (fun t x => R t x * w t x) (hRc.mul hwc)
    have hHi := hi (fun t x => Hess u t x * w t x) ((hHc u hu).mul hwc)
    have hleft := hi (fun t x => F t x * w t x) (hFc.mul hwc)
    have hle : (∫ t in s..d, ∫ x, F t x * w t x ∂ν t) ≤
        ∫ t in s..d, k * (A t + RR t + (Module.finrank ℝ E : ℝ) * HH t) + HH t := by
      rw [intervalIntegral.integral_of_le hsd, intervalIntegral.integral_of_le hsd,
        ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc]
      apply integral_mono_ae ((intervalIntegrable_iff_integrableOn_Icc_of_le hsd).mp hleft)
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hsd).mp
          (((hAi.add hRi).add (hHi.const_mul _)).const_mul k |>.add hHi))
      rw [← restrict_Ioo_eq_restrict_Icc]
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have ht' : t ∈ band := ⟨ht.1.le, ht.2.le⟩
      have hw := continuousOn_univ.mp (hwc.uncurry_left t ht')
      have hr := continuousOn_univ.mp ((show
        ContinuousOn (Function.uncurry (fun t x => R t x * w t x))
        (band ×ˢ univ) from hRc.mul hwc).uncurry_left t ht')
      have hh := continuousOn_univ.mp ((show
        ContinuousOn (Function.uncurry (fun t x => Hess u t x * w t x))
        (band ×ˢ univ) from (hHc u hu).mul hwc).uncurry_left t ht')
      have hf := continuousOn_univ.mp ((show
        ContinuousOn (Function.uncurry (fun t x => F t x * w t x))
        (band ×ˢ univ) from hFc.mul hwc).uncurry_left t ht')
      have hwi := hsi t ht' _ hw
      have hri := hsi t ht' _ hr
      have hhi := hsi t ht' _ hh
      have hb : (∫ x, F t x * w t x ∂ν t) ≤
          ∫ x, k * (w t x + R t x * w t x +
            (Module.finrank ℝ E : ℝ) * (Hess u t x * w t x)) +
              Hess u t x * w t x ∂ν t := by
        apply integral_mono (hsi t ht' _ hf)
          ((((hwi.add hri).add (hhi.const_mul _)).const_mul k).add hhi)
        intro x
        have hx := mul_le_mul_of_nonneg_right (hpoint t ht x)
          (Real.exp_pos ((α₀ / 2) * f t x)).le
        simpa only [Pi.add_apply, Pi.mul_apply, w, add_mul, mul_assoc, one_mul] using hx
      have hni : Integrable (fun x => (Module.finrank ℝ E : ℝ) * (Hess u t x * w t x))
          (ν t) := hhi.const_mul _
      have hsum : Integrable (fun x => w t x + R t x * w t x +
          (Module.finrank ℝ E : ℝ) * (Hess u t x * w t x)) (ν t) := (hwi.add hri).add hni
      rw [integral_add (hsum.const_mul k) hhi, integral_const_mul,
        integral_add (f := fun x => w t x + R t x * w t x)
          (g := fun x => (Module.finrank ℝ E : ℝ) * (Hess u t x * w t x))
          (hwi.add hri) hni,
        integral_add (f := fun x => w t x) (g := fun x => R t x * w t x) hwi hri,
        integral_const_mul] at hb
      exact hb
    rw [intervalIntegral.integral_add (((hAi.add hRi).add (hHi.const_mul _)).const_mul k) hHi,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (hAi.add hRi) (hHi.const_mul _),
      intervalIntegral.integral_add hAi hRi, intervalIntegral.integral_const_mul] at hle
    exact hle.trans (add_le_add
      (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hMbound hRbound)
        (mul_le_mul_of_nonneg_left hHbound (Nat.cast_nonneg _))) hk) hHbound)
  let wa := fun t x => Real.exp (2 * α * f t x)
  have hwac : ContinuousOn (Function.uncurry wa) (band ×ˢ univ) :=
    Real.continuous_exp.comp_continuousOn (hfc.continuousOn.const_mul (2 * α))
  have henvelope (t : ℝ) (ht : t ∈ band) (x : M) : wa t x ≤ Z * w t x := by
    have hpot := h.kernelPotential_ge hS hK hg ha hTb
      (fun r hr => hflow ⟨hr.1, hr.2.trans_le hTb⟩)
      (fun r hr => hcarrier ⟨hr.1, hr.2.trans hTb⟩)
      hη.1 hδη (by simpa only [SolutionOn.family_metric, one_pow] using hanchor)
      (hbands.1 ht) x
    simp only [SolutionOn.family_metric] at hpot
    have hdiff : 0 ≤ α₀ / 2 - 2 * α := by linarith only [hα.2]
    have hmul := mul_le_mul_of_nonneg_left (neg_le_neg hpot) hdiff
    have hpos := mul_nonneg (by linarith only [hα.1] : 0 ≤ 2 * α) hP
    have he : 2 * α * f t x ≤ (α₀ / 2) * P + (α₀ / 2) * f t x := by
      dsimp only [P, f, g] at *
      nlinarith only [hmul, hpos]
    have hh := Real.exp_le_exp.mpr he
    simpa only [Real.exp_add] using hh
  have hfinal : (∫ t in s..d, ∫ x, F t x * wa t x ∂ν t) ≤ Z * B₀ := by
    have hh := intervalIntegral.integral_mono_on hsd (hi (fun t x => F t x * wa t x) (hFc.mul hwac))
      ((hi (fun t x => F t x * w t x) (hFc.mul hwc)).const_mul Z) (fun t ht => by
        have hvs := hsi t ht _ (continuousOn_univ.mp ((show
          ContinuousOn (Function.uncurry (fun t x => F t x * wa t x))
          (band ×ˢ univ) from hFc.mul hwac).uncurry_left t ht))
        have hws := hsi t ht _ (continuousOn_univ.mp ((show
          ContinuousOn (Function.uncurry (fun t x => F t x * w t x))
          (band ×ˢ univ) from hFc.mul hwc).uncurry_left t ht))
        rw [← integral_const_mul]
        apply integral_mono hvs (hws.const_mul Z)
        intro x
        simpa only [mul_left_comm] using
          mul_le_mul_of_nonneg_left (henvelope t ht x) (hF0 t x))
    rw [intervalIntegral.integral_const_mul] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left hFbound hZ)
  have hcon := hc (fun t x => F t x * wa t x) (hFc.mul hwac)
  have heq : (fun t => ∫ x, F t x * wa t x ∂ν t) =ᵐ[volume.restrict band]
      (fun t => ∫ x, ((Real.sqrt (T - t))⁻¹ * |deriv (fun z => u z x) t| + Hess u t x) *
        wa t x ∂ν t) := by
    filter_upwards [RicciFlow.Analysis.Calculus.eventually_deriv_eq_derivWithin_Icc u s d]
      with t ht
    apply integral_congr_ae
    filter_upwards with x
    dsimp only [F, du, band]
    rw [← ht x]
  refine ⟨hcon.integrableOn_Icc.congr heq, ?_⟩
  have heqi := intervalIntegral.integral_integral_derivWithin_Icc_eq hsd ν u
    (fun t x y => ((Real.sqrt (T - t))⁻¹ * |y| + Hess u t x) * wa t x)
  change (∫ t in s..d, ∫ x, F t x * wa t x ∂ν t) = _ at heqi
  rw [← heqi]
  exact hfinal.trans ((le_abs_self _).trans (by linarith only [abs_nonneg (Z * B₀)]))

end RicciFlow.Bamler.Structure
