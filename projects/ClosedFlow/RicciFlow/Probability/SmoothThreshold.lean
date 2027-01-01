/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.SmoothTransitionIntegral
import RicciFlow.MeasureTheory.Integral.CompactParameter
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! # Centered first moments controlled by smooth threshold variance

The affine threshold integral and the Bernoulli variance inequality yield the
bound for every positive smoothing width, including constant functions.
-/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal NNReal

namespace ProbabilityTheory
section Compact
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [T2Space X] [CompactSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- Centered L1 deviation is bounded by integrated variance of smooth thresholds. -/
theorem integral_abs_sub_integral_le_smoothThreshold
    {h : X → ℝ} (hh : Continuous h) {ε L U : ℝ} (hε : 0 < ε)
    (hb : ∀ x, L + ε ≤ h x ∧ h x ≤ U) :
    (∫ x, |h x - ∫ y, h y ∂μ| ∂μ) ≤
      2 * ∫ r in Icc L U,
        (∫ x, Real.smoothTransition ((h x-r)/ε) ∂μ) *
          (1 - ∫ x, Real.smoothTransition ((h x-r)/ε) ∂μ) := by
  let F : ℝ → X → ℝ := fun r x => Real.smoothTransition ((h x-r)/ε)
  let A : ℝ → ℝ := fun r => ∫ x, F r x ∂μ
  let c : ℝ := -L + ε*((∫ r in (0 : ℝ)..1, Real.smoothTransition r)-1)
  have hF : Continuous (Function.uncurry F) :=
    Real.smoothTransition.continuous.comp
      (((hh.comp continuous_snd).sub continuous_fst).div_const ε)
  have hA : Continuous A := continuous_integral_of_compact hF
  have hFi (r : ℝ) : Integrable (F r) μ :=
    (hF.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hAb (r : ℝ) : A r ∈ Icc (0 : ℝ) 1 := by
    constructor
    · exact integral_nonneg (fun x => Real.smoothTransition.nonneg _)
    · have hm := integral_mono (hFi r) (integrable_const (1 : ℝ))
        (fun x => Real.smoothTransition.le_one ((h x-r)/ε))
      simpa using hm
  have hLU : L ≤ U := by
    have : Nonempty X := nonempty_of_isProbabilityMeasure μ
    obtain ⟨x⟩ := this
    exact le_trans (by linarith [(hb x).1]) (hb x).2
  have hFint (x : X) : (∫ r in Icc L U, F r x) = h x+c := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hLU]
    rw [Real.smoothTransition.intervalIntegral_scaled hε (hb x).1 (hb x).2]
    dsimp [c]
    ring
  have hhi : Integrable h μ :=
    hh.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hmean : (∫ r in Icc L U, A r) = (∫ y, h y ∂μ)+c := by
    rw [integral_Icc_integral_swap_of_continuous hF]
    simp_rw [hFint]
    rw [integral_add hhi (integrable_const _)]
    simp
  let Q : ℝ → X → ℝ := fun r x => F r x+A r-2*F r x*A r
  have hQ : Continuous (Function.uncurry Q) :=
    (hF.add (hA.comp continuous_fst)).sub ((continuous_const.mul hF).mul (hA.comp continuous_fst))
  have hQint (r : ℝ) : (∫ x, Q r x ∂μ) = 2*A r*(1-A r) := by
    dsimp only [Q]
    have hiadd : Integrable (fun x => F r x+A r) μ := (hFi r).add (integrable_const (A r))
    have himul : Integrable (fun x => 2*F r x*A r) μ := ((hFi r).const_mul 2).mul_const (A r)
    rw [integral_sub hiadd himul, integral_add (hFi r) (integrable_const (A r))]
    simp only [integral_mul_const, integral_const_mul, integral_const, Measure.real,
      measure_univ, ENNReal.toReal_one, one_smul]
    change A r+A r-2*A r*A r=2*A r*(1-A r)
    ring
  have hpt (x : X) : |h x-∫ y, h y ∂μ| ≤ ∫ r in Icc L U, Q r x := by
    have hFc : Continuous (fun r => F r x) := hF.comp (continuous_id.prodMk continuous_const)
    have he : (∫ r in Icc L U, F r x-A r) = h x-∫ y, h y ∂μ := by
      rw [integral_sub hFc.continuousOn.integrableOn_Icc hA.continuousOn.integrableOn_Icc,
        hFint, hmean]
      ring
    rw [← he]
    apply abs_integral_le_integral_abs.trans
    apply integral_mono (hFc.sub hA).abs.continuousOn.integrableOn_Icc
      (hQ.comp (continuous_id.prodMk continuous_const)).continuousOn.integrableOn_Icc
    intro r
    have hu0 := Real.smoothTransition.nonneg ((h x-r)/ε)
    have hu1 := Real.smoothTransition.le_one ((h x-r)/ε)
    have hv0 := (hAb r).1
    have hv1 := (hAb r).2
    change |F r x-A r| ≤ F r x+A r-2*F r x*A r
    change 0 ≤ F r x at hu0
    change F r x ≤ 1 at hu1
    apply abs_le.mpr
    constructor <;> nlinarith [mul_nonneg hu0 (sub_nonneg.mpr hv1),
      mul_nonneg hv0 (sub_nonneg.mpr hu1)]
  have hQi : Integrable (fun x => ∫ r in Icc L U, Q r x) μ :=
    (integrable_Icc_prod_of_continuous hQ L U).integral_prod_right
  have hbound := integral_mono
    ((hh.sub continuous_const).abs.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) hQi hpt
  rw [← integral_Icc_integral_swap_of_continuous hQ] at hbound
  simp_rw [hQint] at hbound
  convert hbound using 1
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with r
  dsimp [A,F]
  ring

end Compact
end ProbabilityTheory
