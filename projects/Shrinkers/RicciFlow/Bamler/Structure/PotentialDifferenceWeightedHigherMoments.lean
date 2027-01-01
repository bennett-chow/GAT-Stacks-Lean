/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.PotentialDifferenceWeightedBudget
import RicciFlow.Bamler.Entropy.KernelPotentialDifferenceMoments
import RicciFlow.Bamler.Structure.WeightedGradientFourth
import RicciFlow.Geometry.Flow.RicciFlow.WeightedTimeDerivativeSquareFromResidual

/-! # Uniform weighted higher moments of the original two-pole potential difference -/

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

/-- Genuine original two-pole data give a uniform weighted higher-moment bound. -/
theorem exists_kernelPotentialDifference_weighted_higher_moment_bound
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
        ((T - t)⁻¹ ^ 5 * (u t x) ^ 8 +
          (T - t)⁻¹ * (normGradSqFun (S.base.metric t) (u t) x) ^ 2 +
          (deriv (fun z => u z x) t) ^ 2) *
            Real.exp (2 * α * kernelPotential S.base.metric K t T p x)
              ∂conjugateKernelMeasure S.base.metric K T p t
      IntegrableOn F (Icc (T - L) (T - θ)) ∧
        (∫ t in (T - L)..(T - θ), F t) ≤ B := by
  obtain ⟨BH, _, hHpublic⟩ :=
    exists_kernelPotentialDifference_weighted_budget_bound n hn Y D θ L hθ hlength
  let α₀ : ℝ := 1 / (5120 * ((n : ℝ) + 2))
  let η := twoPoleInnerBand θ L 1
  let C := splittingWeightedComparisonBound n Y D θ (α₀ / 2) α₀
  let En := selfsimilarWeightedEnergyBound n Y η
  let Vn := weightedBracketSecondMomentBound n Y η
  let P8 := weightedPotentialMomentBound n Y 8
  let Mn := (L - θ) * Real.exp ((n : ℝ) + 1)
  let A8 := ((n : ℝ) / 2 + |Y|) ^ 8
  let U8 := 16384 * ((L + 1) ^ 8 * C * ((L - θ) * P8) +
    L ^ 8 * ((L - θ) * P8) + A8 * Mn)
  let G4 := 8 * (C * (L + 1) ^ 3 + L ^ 3) * En
  let Qn := 2 * (C + 1) * Vn
  let P := weightedPotentialLowerConstant n (Y + 1)
  let Z := Real.exp ((α₀ / 2) * P)
  let B₀ := Z * (θ⁻¹ ^ 5 * U8 + θ⁻¹ * G4) + 2 * (Z * Qn + (n : ℝ) * BH)
  refine ⟨1 + |B₀|, by positivity, ?_⟩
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
  have hmono (v z : ℝ → M → ℝ)
      (hv : ContinuousOn (Function.uncurry v) (band ×ˢ univ))
      (hz : ContinuousOn (Function.uncurry z) (band ×ˢ univ))
      (hvz : ∀ t ∈ band, ∀ x, v t x ≤ z t x) :
      (∫ t in s..d, ∫ x, v t x ∂ν t) ≤ ∫ t in s..d, ∫ x, z t x ∂ν t := by
    apply intervalIntegral.integral_mono_on hsd (hi v hv) (hi z hz)
    intro t ht
    exact integral_mono
      (hsi t ht _ (continuousOn_univ.mp (hv.uncurry_left t ht)))
      (hsi t ht _ (continuousOn_univ.mp (hz.uncurry_left t ht))) (hvz t ht)
  have hadd (v z : ℝ → M → ℝ)
      (hv : ContinuousOn (Function.uncurry v) (band ×ˢ univ))
      (hz : ContinuousOn (Function.uncurry z) (band ×ˢ univ)) :
      (∫ t in s..d, ∫ x, v t x + z t x ∂ν t) =
        (∫ t in s..d, ∫ x, v t x ∂ν t) + ∫ t in s..d, ∫ x, z t x ∂ν t := by
    calc
      _ = ∫ t in s..d, ((∫ x, v t x ∂ν t) + ∫ x, z t x ∂ν t) := by
        apply intervalIntegral.integral_congr
        intro t ht
        have ht' : t ∈ band := by simpa only [uIcc_of_le hsd] using ht
        exact integral_add
          (hsi t ht' _ (continuousOn_univ.mp (hv.uncurry_left t ht')))
          (hsi t ht' _ (continuousOn_univ.mp (hz.uncurry_left t ht')))
      _ = _ := intervalIntegral.integral_add (hi v hv) (hi z hz)
  have haU : a ≤ splittingStart U δ 1 := ha.trans (sub_le_sub_right horder _)
  have heU : α₀ / 2 ∈ Icc (0 : ℝ) α₀ := ⟨by positivity, by linarith only [hα₀]⟩
  have heT : (α₀ / 2) / 2 ∈ Icc (0 : ℝ) α₀ := ⟨by positivity, by linarith only [hα₀]⟩
  have hα₀quarter : α₀ ≤ 1 / 4 := by
    dsimp only [α₀]
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [show (0 : ℝ) ≤ Module.finrank ℝ E from Nat.cast_nonneg _]
  have hMbound : (∫ t in s..d, ∫ x, w t x ∂ν t) ≤ Mn := by
    have hh := intervalIntegral.integral_mono_on hsd (hi w hwc)
      (intervalIntegrable_const (c := Real.exp ((Module.finrank ℝ E : ℝ) + 1)))
      (fun t ht => h.integral_exp_potential_le hS hK hg ha hTb
        (fun r hr => hflow ⟨hr.1, hr.2.trans_le hTb⟩) hδε
        ⟨by positivity, (by linarith only [hα₀half, hα₀])⟩ (hbands.1 ht))
    simpa only [intervalIntegral.integral_const, smul_eq_mul, s, d,
      show T - θ - (T - L) = L - θ by ring, Mn, SolutionOn.family_metric] using hh
  let WU := pointedNashEntropy g K (U - 1) U q
  let WT := pointedNashEntropy g K (T - 1) T p
  let PU := fun t x => (fU t x - ((Module.finrank ℝ E : ℝ) / 2 + WU)) ^ 8
  let PT := fun t x => (f t x - ((Module.finrank ℝ E : ℝ) / 2 + WT)) ^ 8
  have hPUc : ContinuousOn (Function.uncurry PU) (band ×ˢ univ) :=
    (hfUc.continuousOn.sub continuousOn_const).pow 8
  have hPTc : ContinuousOn (Function.uncurry PT) (band ×ˢ univ) :=
    (hfc.continuousOn.sub continuousOn_const).pow 8
  have habs8 (z : ℝ) : |z| ^ 8 = z ^ 8 := by
    calc
      _ = (|z| ^ 2) ^ 4 := by ring
      _ = (z ^ 2) ^ 4 := by rw [sq_abs]
      _ = _ := by ring
  have hPU := (hsecond.weighted_potential_moment_time_integrable_and_le
    (ε := η) (α := α₀) hS hK hg haU hUb
    (fun t ht => hflow ⟨ht.1, ht.2.trans_le hUb⟩)
    (fun t ht => hcarrier ⟨ht.1, ht.2.trans hUb⟩) hη.1 hδη ⟨hα₀.le, hα₀quarter⟩
    (by simpa only [SolutionOn.family_metric, one_pow] using hanchorU) hsd hbands.2 8).2
  have hPT := (h.weighted_potential_moment_time_integrable_and_le
    (ε := η) (α := α₀ / 2) hS hK hg ha hTb
    (fun t ht => hflow ⟨ht.1, ht.2.trans_le hTb⟩)
    (fun t ht => hcarrier ⟨ht.1, ht.2.trans hTb⟩) hη.1 hδη
    ⟨by positivity, by linarith only [hα₀quarter, hα₀]⟩
    (by simpa only [SolutionOn.family_metric, one_pow] using hanchor) hsd hbands.1 8).2
  simp only [SolutionOn.family_metric, one_pow, habs8] at hPU hPT
  have hPUb : (∫ t in s..d, ∫ x, PU t x * w t x ∂ν t) ≤ C * ((L - θ) * P8) := by
    have hh := (transfer PU hPUc (fun _ _ _ => by dsimp only [PU]; positivity)).trans
      (mul_le_mul_of_nonneg_left hPU hC)
    simpa only [s, d, show T - θ - (T - L) = L - θ by ring] using hh
  have hPTb : (∫ t in s..d, ∫ x, PT t x * w t x ∂ν t) ≤ (L - θ) * P8 := by
    simpa only [s, d, show T - θ - (T - L) = L - θ by ring] using hPT
  have hWU : WU ≤ 0 := by
    have hinv : 1 ≤ δ⁻¹ := (one_le_inv₀ h.epsilon_pos).mpr h.epsilon_lt_one.le
    have ha' : a ≤ T - δ⁻¹ := by simpa only [splittingStart, one_pow, mul_one] using ha
    exact pointedNashEntropy_nonpos S hS hK hg hUb
      (fun t ht => hflow ⟨ht.1, ht.2.trans_le hUb⟩)
      (fun t ht => hcarrier ⟨ht.1, ht.2.trans hUb⟩)
      (show (1 : ℝ) ∈ Ioc 0 (U - a) from
        ⟨by norm_num, by linarith only [ha', hinv, horder]⟩) q
  have hanchorAbs : |(Module.finrank ℝ E : ℝ) / 2 + WU| ≤
      (Module.finrank ℝ E : ℝ) / 2 + |Y| := by
    have habsWU : |WU| ≤ |Y| := by
      rw [abs_of_nonpos hWU]
      change -Y ≤ WU at hanchorU
      linarith only [hanchorU, le_abs_self Y]
    calc
      _ ≤ |(Module.finrank ℝ E : ℝ) / 2| + |WU| := abs_add_le _ _
      _ = (Module.finrank ℝ E : ℝ) / 2 + |WU| := by rw [abs_of_nonneg (by positivity)]
      _ ≤ _ := add_le_add le_rfl habsWU
  have hanchor8 : ((Module.finrank ℝ E : ℝ) / 2 + WU) ^ 8 ≤ A8 := by
    simpa only [habs8] using pow_le_pow_left₀ (abs_nonneg _) hanchorAbs 8
  have hgap8 : (U - T) ^ 8 ≤ 1 := by
    simpa only [one_pow] using pow_le_pow_left₀ (sub_nonneg.mpr horder) hgap1 8
  have hconst : (U - T) ^ 8 * ((Module.finrank ℝ E : ℝ) / 2 + WU) ^ 8 ≤ A8 := by
    have hh := mul_le_mul hgap8 hanchor8
      (by rw [← habs8]; exact pow_nonneg (abs_nonneg _) 8) (by norm_num)
    simpa only [one_mul] using hh
  have hu8c : ContinuousOn (Function.uncurry (fun t x => (u t x) ^ 8))
      (band ×ˢ univ) := hu.continuousOn.pow 8
  have hu8bound : (∫ t in s..d, ∫ x, (u t x) ^ 8 * w t x ∂ν t) ≤ U8 := by
    have hsplit : (∫ t in s..d, ∫ x, (L ^ 8 * PT t x + A8) * w t x ∂ν t) =
        L ^ 8 * (∫ t in s..d, ∫ x, PT t x * w t x ∂ν t) +
          A8 * ∫ t in s..d, ∫ x, w t x ∂ν t := by
      have hh := hadd (fun t x => L ^ 8 * (PT t x * w t x))
        (fun t x => A8 * w t x) ((hPTc.mul hwc).const_mul _) (hwc.const_mul _)
      simpa only [add_mul, mul_assoc, integral_const_mul,
        intervalIntegral.integral_const_mul] using hh
    have hh := moving_integral_le_const_mul_add hK hg has hsd hdT hTb p
      (fun t x => (u t x) ^ 8 * w t x)
      (fun t x => (L + 1) ^ 8 * PU t x * w t x)
      (fun t x => (L ^ 8 * PT t x + A8) * w t x)
      (by convert hu8c.mul hwc using 1; funext z; rfl)
      (by convert (hPUc.const_mul ((L + 1) ^ 8)).mul hwc using 1; funext z; rfl)
      (by
        convert ((hPTc.const_mul (L ^ 8)).add (continuousOn_const (c := A8))).mul hwc using 1
        funext z
        rfl) 16384
      (fun t ht x => by
        have hτT : 0 ≤ T - t := sub_nonneg.mpr (ht.2.trans hdT.le)
        have hτU : 0 ≤ U - t := sub_nonneg.mpr (ht.2.trans hdU.le)
        have hTpow := pow_le_pow_left₀ hτT
          (show T - t ≤ L by dsimp only [s] at ht; linarith only [ht.1]) 8
        have hUpow := pow_le_pow_left₀ hτU
          (show U - t ≤ L + 1 by dsimp only [s] at ht; linarith only [ht.1, hgap1]) 8
        have hpoint := kernelPotentialDifference_pow_eight_le g K T U 1 p q t x
        have hPU0 : 0 ≤ PU t x := by dsimp only [PU]; positivity
        have hPT0 : 0 ≤ PT t x := by dsimp only [PT]; positivity
        have hsum := add_le_add (add_le_add
          (mul_le_mul_of_nonneg_right hUpow hPU0)
          (mul_le_mul_of_nonneg_right hTpow hPT0)) hconst
        simp only [one_pow] at hpoint
        have hh := hpoint.trans (mul_le_mul_of_nonneg_left hsum (by norm_num))
        simpa only [u, w, add_mul, mul_assoc, add_assoc] using
          mul_le_mul_of_nonneg_right hh (Real.exp_pos ((α₀ / 2) * f t x)).le)
    rw [hsplit] at hh
    simp only [mul_assoc, integral_const_mul, intervalIntegral.integral_const_mul] at hh
    have hu0 : 0 ≤ (L + 1) ^ 8 := by positivity
    have ht0 : 0 ≤ L ^ 8 := by positivity
    have ha0 : 0 ≤ A8 := by dsimp only [A8]; positivity
    have hb := mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left hPUb hu0)
        (add_le_add (mul_le_mul_of_nonneg_left hPTb ht0)
          (mul_le_mul_of_nonneg_left hMbound ha0))) (show (0 : ℝ) ≤ 16384 by norm_num)
    exact hh.trans (by simpa only [U8, add_assoc, mul_assoc] using hb)
  let qu := fun t => normGradSqFun (g t) (u t)
  let qU := fun t => normGradSqFun (g t) (fU t)
  let qT := fun t => normGradSqFun (g t) (f t)
  have hquc : ContinuousOn (Function.uncurry qu) (band ×ˢ univ) :=
    gradient_norm_sq_continuousOn_family g hmetric u hu
  have hqu2c : ContinuousOn (Function.uncurry (fun t x => (qu t x) ^ 2))
      (band ×ˢ univ) := by
    convert hquc.pow 2 using 1
    funext z
    rfl
  have hqUc : ContinuousOn (Function.uncurry qU) (band ×ˢ univ) :=
    gradient_norm_sq_continuousOn_family g hmetric fU hfUc
  have hqTc : ContinuousOn (Function.uncurry qT) (band ×ˢ univ) :=
    gradient_norm_sq_continuousOn_family g hmetric f hfc
  let XU := fun t x => (U - t) ^ 4 * (qU t x) ^ 2
  let XT := fun t x => (T - t) ^ 4 * (qT t x) ^ 2
  have hXUc : ContinuousOn (Function.uncurry XU) (band ×ˢ univ) :=
    ((continuousOn_const.sub continuousOn_fst).pow 4).mul (hqUc.pow 2)
  have hXTc : ContinuousOn (Function.uncurry XT) (band ×ˢ univ) :=
    ((continuousOn_const.sub continuousOn_fst).pow 4).mul (hqTc.pow 2)
  have hGU := (hsecond.weighted_gradient_fourth_on_subband (ε := η) (α := α₀ / 2)
    hS hK hg haU hUb (fun t ht => hflow ⟨ht.1, ht.2.trans_le hUb⟩)
    (fun t ht => hcarrier ⟨ht.1, ht.2.trans hUb⟩) hη.1 hδη heU
    (by simpa only [SolutionOn.family_metric, one_pow] using hanchorU) hsd hbands.2).2
  have hGT := (h.weighted_gradient_fourth_on_subband (ε := η) (α := (α₀ / 2) / 2)
    hS hK hg ha hTb (fun t ht => hflow ⟨ht.1, ht.2.trans_le hTb⟩)
    (fun t ht => hcarrier ⟨ht.1, ht.2.trans hTb⟩) hη.1 hδη heT
    (by simpa only [SolutionOn.family_metric, one_pow] using hanchor) hsd hbands.1).2
  simp only [SolutionOn.family_metric,
    show (2 : ℝ) * (α₀ / 2) = α₀ by ring] at hGU
  simp only [SolutionOn.family_metric,
    show (2 : ℝ) * ((α₀ / 2) / 2) = α₀ / 2 by ring] at hGT
  have hGUb : (∫ t in s..d, ∫ x, XU t x * w t x ∂ν t) ≤ C * ((L + 1) ^ 3 * En) := by
    have hUpow := pow_le_pow_left₀ (sub_nonneg.mpr (hsd.trans hdU.le))
      (show U - s ≤ L + 1 by dsimp only [s]; linarith only [hgap1]) 3
    have hb := hGU.trans (mul_le_mul_of_nonneg_right hUpow hEn)
    exact (transfer XU hXUc (fun t ht x =>
      mul_nonneg (pow_nonneg (sub_nonneg.mpr (ht.2.trans hdU.le)) 4) (sq_nonneg _))).trans
        (mul_le_mul_of_nonneg_left hb hC)
  have hGTb : (∫ t in s..d, ∫ x, XT t x * w t x ∂ν t) ≤ L ^ 3 * En := by
    simpa only [s, sub_sub_cancel] using hGT
  have hGbound : (∫ t in s..d, ∫ x, (qu t x) ^ 2 * w t x ∂ν t) ≤ G4 := by
    have hh := moving_integral_le_const_mul_add hK hg has hsd hdT hTb p
      (fun t x => (qu t x) ^ 2 * w t x) (fun t x => XU t x * w t x)
      (fun t x => XT t x * w t x)
      (by convert hqu2c.mul hwc using 1; funext z; rfl)
      (hXUc.mul hwc) (hXTc.mul hwc) 8 (fun t ht x => by
        have hb := normGradSq_kernelPotentialDifference_sq_le hK (has.trans ht.1)
          (ht.2.trans_lt hdT) (ht.2.trans_lt hdU) hTb hUb 1 p q x
        simpa only [qu, u, g, XU, XT, qU, qT, fU, f, w, add_mul, mul_assoc] using
          mul_le_mul_of_nonneg_right hb (Real.exp_pos ((α₀ / 2) * f t x)).le)
    have hb := hh.trans (mul_le_mul_of_nonneg_left (add_le_add hGUb hGTb) (by norm_num))
    convert hb using 1
    ring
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
  have lower_weight (v : ℝ → M → ℝ)
      (hv : ContinuousOn (Function.uncurry v) (band ×ˢ univ))
      (hv0 : ∀ t ∈ band, ∀ x, 0 ≤ v t x) {A : ℝ}
      (hb : (∫ t in s..d, ∫ x, v t x * w t x ∂ν t) ≤ A) :
      (∫ t in s..d, ∫ x, v t x * wa t x ∂ν t) ≤ Z * A := by
    have hh := hmono (fun t x => v t x * wa t x)
      (fun t x => Z * (v t x * w t x)) (hv.mul hwac) ((hv.mul hwc).const_mul Z)
      (fun t ht x => by
        simpa only [mul_left_comm] using
          mul_le_mul_of_nonneg_left (henvelope t ht x) (hv0 t ht x))
    simp only [integral_const_mul, intervalIntegral.integral_const_mul] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left hb hZ)
  have hu8a := lower_weight (fun t x => (u t x) ^ 8) hu8c
    (fun _ _ _ => by positivity) hu8bound
  have hG4a := lower_weight (fun t x => (qu t x) ^ 2) hqu2c
    (fun _ _ _ => sq_nonneg _) hGbound
  have hRa := lower_weight R hRc (fun _ _ _ => sq_nonneg _) hRbound
  let du := fun t x => derivWithin (fun r => u r x) band t
  have hduc : ContinuousOn (Function.uncurry du) (band ×ˢ univ) :=
    (hu.derivWithin_fst (uniqueDiffOn_Icc hsd') (m := ∞) (by simp)).continuousOn
  let Fsmall := fun t x => (Real.sqrt (T - t))⁻¹ * |du t x| + Hess u t x
  have hrootc : ContinuousOn (fun z : ℝ × M => (Real.sqrt (T - z.1))⁻¹)
      (band ×ˢ univ) := (continuousOn_const.sub continuousOn_fst).sqrt.inv₀
    (fun z hz => ne_of_gt (Real.sqrt_pos.mpr (sub_pos.mpr (hz.1.2.trans_lt hdT))))
  have hsmallc : ContinuousOn (Function.uncurry Fsmall) (band ×ˢ univ) :=
    (hrootc.mul hduc.abs).add (hHc u hu)
  have hHbound : (∫ t in s..d, ∫ x, Hess u t x * wa t x ∂ν t) ≤ BH := by
    have hh := hmono (fun t x => Hess u t x * wa t x)
      (fun t x => Fsmall t x * wa t x) ((hHc u hu).mul hwac) (hsmallc.mul hwac)
      (fun t _ x => mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
          (abs_nonneg _))) (Real.exp_pos _).le)
    have hpub := (hHpublic rfl S h hsecond hS hK hg hflow hcarrier
      ha hTb hUb horder hgap hsmall hα hanchor hanchorU hD0 hDU).2
    have heq := intervalIntegral.integral_integral_derivWithin_Icc_eq hsd ν u
      (fun t x y => ((Real.sqrt (T - t))⁻¹ * |y| + Hess u t x) * wa t x)
    change (∫ t in s..d, ∫ x, Fsmall t x * wa t x ∂ν t) = _ at heq
    exact hh.trans (heq.trans_le hpub)
  have hRactual : (∫ t in s..d, ∫ x,
      (deriv (fun r => u r x) t - laplacian (LeviCivita (g t)) (g t) (u t) x) ^ 2 *
        wa t x ∂ν t) ≤ Z * Qn := by
    have heq : (∫ t in s..d, ∫ x,
        (deriv (fun r => u r x) t - laplacian (LeviCivita (g t)) (g t) (u t) x) ^ 2 *
          wa t x ∂ν t) = ∫ t in s..d, ∫ x, R t x * wa t x ∂ν t := by
      simp only [intervalIntegral.integral_of_le hsd, ← integral_Icc_eq_integral_Ioc]
      apply integral_congr_ae
      rw [← restrict_Ioo_eq_restrict_Icc]
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      apply integral_congr_ae
      filter_upwards with x
      have hres := kernelPotentialDifference_heat_eq_centered_brackets S hS hK hg hflow
        ⟨has.trans_lt ht.1, lt_min (ht.2.trans hdT) (ht.2.trans hdU)⟩ hTb hUb 1 p q x
      simp only [SolutionOn.family_metric, one_pow] at hres
      change (_ - _) ^ 2 * wa t x = (-V t x + W t x) ^ 2 * wa t x
      rw [hres]
    exact heq.trans_le hRa
  have hdu := weighted_time_deriv_sq_integrable_and_le_of_heat_residual S hS hK hg
    has hsd hdT hTb hbc p u wa hu hwac (fun _ _ _ => (Real.exp_pos _).le) hHbound hRactual
  have hduB : (∫ t in s..d, ∫ x, (du t x) ^ 2 * wa t x ∂ν t) ≤
      2 * (Z * Qn + (Module.finrank ℝ E : ℝ) * BH) := by
    rw [intervalIntegral.integral_integral_derivWithin_Icc_eq hsd ν u
      (fun t x y => y ^ 2 * wa t x)]
    exact hdu.2
  have hinvc : ContinuousOn (fun z : ℝ × M => (T - z.1)⁻¹) (band ×ˢ univ) :=
    (continuousOn_const.sub continuousOn_fst).inv₀
      (fun z hz => ne_of_gt (sub_pos.mpr (hz.1.2.trans_lt hdT)))
  let F := fun t x => ((T - t)⁻¹ ^ 5 * (u t x) ^ 8 +
    (T - t)⁻¹ * (qu t x) ^ 2 + (du t x) ^ 2) * wa t x
  have hFc : ContinuousOn (Function.uncurry F) (band ×ˢ univ) :=
    ((((hinvc.pow 5).mul hu8c).add (hinvc.mul (hquc.pow 2))).add
      (hduc.pow 2)).mul hwac
  let F1 := fun t x => θ⁻¹ ^ 5 * ((u t x) ^ 8 * wa t x)
  let F2 := fun t x => θ⁻¹ * ((qu t x) ^ 2 * wa t x)
  let F3 := fun t x => (du t x) ^ 2 * wa t x
  have hF1c : ContinuousOn (Function.uncurry F1) (band ×ˢ univ) :=
    (hu8c.mul hwac).const_mul _
  have hF2c : ContinuousOn (Function.uncurry F2) (band ×ˢ univ) :=
    ((hquc.pow 2).mul hwac).const_mul _
  have hF3c : ContinuousOn (Function.uncurry F3) (band ×ˢ univ) :=
    (hduc.pow 2).mul hwac
  have hfinal : (∫ t in s..d, ∫ x, F t x ∂ν t) ≤ B₀ := by
    have hh := hmono F (fun t x => F1 t x + F2 t x + F3 t x) hFc
      ((hF1c.add hF2c).add hF3c) (fun t ht x => by
        have hτ : θ ≤ T - t := by
          change T - L ≤ t ∧ t ≤ T - θ at ht
          linarith only [ht.2]
        have hinv := inv_anti₀ hθ.1 hτ
        have hpow := pow_le_pow_left₀ (inv_nonneg.mpr (hθ.1.le.trans hτ)) hinv 5
        have hu0 : 0 ≤ (u t x) ^ 8 := by positivity
        have hp : (T - t)⁻¹ ^ 5 * (u t x) ^ 8 + (T - t)⁻¹ * (qu t x) ^ 2 +
            (du t x) ^ 2 ≤ θ⁻¹ ^ 5 * (u t x) ^ 8 + θ⁻¹ * (qu t x) ^ 2 + (du t x) ^ 2 :=
          add_le_add (add_le_add (mul_le_mul_of_nonneg_right hpow hu0)
            (mul_le_mul_of_nonneg_right hinv (sq_nonneg (qu t x)))) (le_refl ((du t x) ^ 2))
        simpa only [F, F1, F2, F3, wa, add_mul, mul_assoc] using
          mul_le_mul_of_nonneg_right hp (Real.exp_pos (2 * α * f t x)).le)
    rw [hadd (fun t x => F1 t x + F2 t x) F3 (hF1c.add hF2c) hF3c,
      hadd F1 F2 hF1c hF2c] at hh
    simp only [F1, F2, F3, integral_const_mul, intervalIntegral.integral_const_mul] at hh
    have hb := hh.trans (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left hu8a (pow_nonneg (inv_nonneg.mpr hθ.1.le) 5))
      (mul_le_mul_of_nonneg_left hG4a (inv_nonneg.mpr hθ.1.le))) hduB)
    convert hb using 1
    ring
  have heq : (fun t => ∫ x, F t x ∂ν t) =ᵐ[volume.restrict band]
      (fun t => ∫ x, ((T - t)⁻¹ ^ 5 * (u t x) ^ 8 +
        (T - t)⁻¹ * (qu t x) ^ 2 + (deriv (fun z => u z x) t) ^ 2) * wa t x ∂ν t) := by
    filter_upwards [RicciFlow.Analysis.Calculus.eventually_deriv_eq_derivWithin_Icc u s d]
      with t ht
    apply integral_congr_ae
    filter_upwards with x
    dsimp only [F, du, band]
    rw [← ht x]
  refine ⟨(hc F hFc).integrableOn_Icc.congr heq, ?_⟩
  have heqi := intervalIntegral.integral_integral_derivWithin_Icc_eq hsd ν u
    (fun t x y => ((T - t)⁻¹ ^ 5 * (u t x) ^ 8 + (T - t)⁻¹ * (qu t x) ^ 2 + y ^ 2) *
      wa t x)
  change (∫ t in s..d, ∫ x, F t x ∂ν t) = _ at heqi
  rw [← heqi]
  exact hfinal.trans ((le_abs_self _).trans (by linarith only [abs_nonneg B₀]))

end RicciFlow.Bamler.Structure
