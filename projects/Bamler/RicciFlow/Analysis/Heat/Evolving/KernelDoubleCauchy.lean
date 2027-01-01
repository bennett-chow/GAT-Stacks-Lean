/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.Integral.DoubleCauchy
import RicciFlow.Analysis.Heat.Evolving.MomentMeasureTransfer

/-! # Double-Cauchy transfer for actual moving conjugate kernels

The slice measures genuinely vary with time. Compactness and joint continuity
derive all integrabilities; actual measure domination transfers the error bound.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open scoped Manifold ContDiff ENNReal

namespace RicciFlow.Analysis.Heat.Evolving

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Double Cauchy for a continuous observable against an actual moving kernel.
The real weight may have either sign, and zero moments are allowed. -/
theorem moving_integral_mul_abs_le_double_cauchy
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s d T : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hsd : s ≤ d) (hdT : d < T) (hTb : T ≤ b)
    (p : M) (F w : ℝ → M → ℝ)
    (hF : ContinuousOn (Function.uncurry F) (Icc s d ×ˢ univ))
    (hw : ContinuousOn (Function.uncurry w) (Icc s d ×ˢ univ))
    (hF0 : ∀ t ∈ Icc s d, ∀ x, 0 ≤ F t x) :
    let μ := fun t => conjugateKernelMeasure g K T p t
    let A := fun t => ∫ x, F t x ∂μ t
    let B := fun t => ∫ x, F t x ^ 2 ∂μ t
    let G := fun t => ∫ x, w t x ^ 4 ∂μ t
    let W := fun t => ∫ x, F t x * |w t x| ∂μ t
    IntegrableOn A (Icc s d) ∧ IntegrableOn B (Icc s d) ∧
      IntegrableOn G (Icc s d) ∧ IntegrableOn W (Icc s d) ∧
      (∫ t in s..d, W t) ≤ Real.sqrt (∫ t in s..d, A t) *
        Real.sqrt (Real.sqrt (∫ t in s..d, B t) * Real.sqrt (∫ t in s..d, G t)) := by
  dsimp only
  let μ := fun t => conjugateKernelMeasure g K T p t
  have htime : Icc s d ⊆ Icc a T := fun t ht => ⟨has.trans ht.1, ht.2.trans hdT.le⟩
  have hAT : a < T := has.trans_lt (hsd.trans_lt hdT)
  have hAc := hK.continuousOn_conjugate_moving_integral hg hAT hTb p htime F hF
  have hBc := hK.continuousOn_conjugate_moving_integral hg hAT hTb p htime
    (fun t x => F t x ^ 2) (by
      intro z hz
      exact (hF z hz).pow 2)
  have hGc := hK.continuousOn_conjugate_moving_integral hg hAT hTb p htime
    (fun t x => w t x ^ 4) (by
      intro z hz
      exact (hw z hz).pow 4)
  have hWc := hK.continuousOn_conjugate_moving_integral hg hAT hTb p htime
    (fun t x => F t x * |w t x|) (hF.mul hw.abs)
  have hslice (t : ℝ) (ht : t ∈ Icc s d) :
      Integrable (F t) (μ t) ∧ Integrable (fun x => F t x ^ 2) (μ t) ∧
      Integrable (fun x => w t x ^ 4) (μ t) ∧ AEStronglyMeasurable (w t) (μ t) := by
    let : IsProbabilityMeasure (μ t) :=
      hK.isProbabilityMeasure_conjugate (has.trans ht.1) (ht.2.trans hdT.le) hTb p
    have hFc : Continuous (F t) := continuousOn_univ.mp (hF.uncurry_left t ht)
    have hwc : Continuous (w t) := continuousOn_univ.mp (hw.uncurry_left t ht)
    exact ⟨hFc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _),
      (hFc.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _),
      (hwc.pow 4).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _),
      hwc.aestronglyMeasurable⟩
  have hae : ∀ᵐ t ∂volume.restrict (Ioc s d), t ∈ Icc s d := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact ⟨ht.1.le, ht.2⟩
  have hb := integrable_iterated_mul_abs_and_integral_le_sqrt_product_moments
    (μ := μ) (f := F) (w := w)
    (hae.mono fun t ht => (hslice t ht).1)
    (hae.mono fun t ht => (hslice t ht).2.1)
    (hae.mono fun t ht => (hslice t ht).2.2.1)
    (hae.mono fun t ht => (hslice t ht).2.2.2)
    (hae.mono fun t ht => hF0 t ht)
    (hAc.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    (hBc.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    (hGc.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    (hWc.integrableOn_Icc.mono_set Ioc_subset_Icc_self).aestronglyMeasurable
  refine ⟨hAc.integrableOn_Icc, hBc.integrableOn_Icc, hGc.integrableOn_Icc,
    hWc.integrableOn_Icc, ?_⟩
  simpa only [intervalIntegral.integral_of_le hsd] using hb.2.2

/-- Actual weighted domination transfers the double-Cauchy error estimate.
All moving-profile integrabilities and continuity of the own expectation are derived. -/
theorem moving_integral_le_double_cauchy_of_measure_le
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M}
    {a b s d T U C : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hsd : s ≤ d) (hdT : d < T) (hdU : d < U)
    (hTb : T ≤ b) (hUb : U ≤ b) (p q : M) (F w : ℝ → M → ℝ)
    (hF : ContinuousOn (Function.uncurry F) (Icc s d ×ˢ univ))
    (hw : ContinuousOn (Function.uncurry w) (Icc s d ×ˢ univ))
    (hF0 : ∀ t ∈ Icc s d, ∀ x, 0 ≤ F t x)
    (hw0 : ∀ t ∈ Icc s d, ∀ x, 0 ≤ w t x) (hC : 0 ≤ C)
    (hmeasure : ∀ t ∈ Icc s d, conjugateKernelMeasure g K U q t ≤
      ENNReal.ofReal C • (conjugateKernelMeasure g K T p t).withDensity
        (fun x => ENNReal.ofReal (w t x))) :
    let μ := fun t => conjugateKernelMeasure g K T p t
    let ν := fun t => conjugateKernelMeasure g K U q t
    let A := fun t => ∫ x, F t x ∂μ t
    let B := fun t => ∫ x, F t x ^ 2 ∂μ t
    let G := fun t => ∫ x, w t x ^ 4 ∂μ t
    let W := fun t => ∫ x, F t x * w t x ∂μ t
    let P := fun t => ∫ x, F t x ∂ν t
    ContinuousOn P (Icc s d) ∧
      IntegrableOn A (Icc s d) ∧ IntegrableOn B (Icc s d) ∧
      IntegrableOn G (Icc s d) ∧ IntegrableOn W (Icc s d) ∧
      IntegrableOn P (Icc s d) ∧
      (∫ t in s..d, P t) ≤ C * Real.sqrt (∫ t in s..d, A t) *
        Real.sqrt (Real.sqrt (∫ t in s..d, B t) * Real.sqrt (∫ t in s..d, G t)) := by
  dsimp only
  obtain ⟨hA, hB, hG, hW, hbound⟩ :=
    moving_integral_mul_abs_le_double_cauchy hK hg has hsd hdT hTb p F w hF hw hF0
  have hWeq : EqOn
      (fun t => ∫ x, F t x * |w t x| ∂conjugateKernelMeasure g K T p t)
      (fun t => ∫ x, F t x * w t x ∂conjugateKernelMeasure g K T p t) (Icc s d) := by
    intro t ht
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      change F t x * |w t x| = F t x * w t x
      rw [abs_of_nonneg (hw0 t ht x)]
  have hWint := intervalIntegral.integral_congr (μ := volume) (a := s) (b := d) (by
    simpa only [uIcc_of_le hsd] using hWeq)
  rw [hWint] at hbound
  have htransfer := moving_integral_integrable_and_le_of_measure_le hK hg has hsd
    hdU hdT hUb hTb q p F w hF hw hF0 hw0 hC hmeasure
  have htime : Icc s d ⊆ Icc a U := fun t ht => ⟨has.trans ht.1, ht.2.trans hdU.le⟩
  have hPc := hK.continuousOn_conjugate_moving_integral hg
    (has.trans_lt (hsd.trans_lt hdU)) hUb q htime F hF
  refine ⟨hPc, hA, hB, hG, hW.congr_fun hWeq measurableSet_Icc, htransfer.1, ?_⟩
  calc
    _ ≤ C * ∫ t in s..d, ∫ x, F t x * w t x
        ∂conjugateKernelMeasure g K T p t := by
      simpa only [mul_comm] using htransfer.2.2
    _ ≤ C * (Real.sqrt (∫ t in s..d, ∫ x, F t x
        ∂conjugateKernelMeasure g K T p t) *
        Real.sqrt (Real.sqrt (∫ t in s..d, ∫ x, F t x ^ 2
          ∂conjugateKernelMeasure g K T p t) *
          Real.sqrt (∫ t in s..d, ∫ x, w t x ^ 4
            ∂conjugateKernelMeasure g K T p t))) :=
      mul_le_mul_of_nonneg_left hbound hC
    _ = _ := (mul_assoc _ _ _).symm

end RicciFlow.Analysis.Heat.Evolving
