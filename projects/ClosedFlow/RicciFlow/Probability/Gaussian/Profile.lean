/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Probability.Gaussian.Quantile

/-!
# Standard Gaussian isoperimetric profile

Actual variance-one density composed with its canonical CDF inverse, zero
endpoint values, continuity on [0,1], symmetry and exact differential laws.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal NNReal

namespace ProbabilityTheory

/-- The variance-one Gaussian isoperimetric profile, with zero endpoint values. -/
def standardGaussianProfile (a : ℝ) : ℝ :=
  if a ∈ Ioo (0 : ℝ) 1 then gaussianPDFReal 0 1 (gaussianQuantile 0 1 a) else 0

/-- The profile is the actual Gaussian density in CDF coordinates. -/
theorem standardGaussianProfile_cdf (x : ℝ) :
    standardGaussianProfile (cdf (gaussianReal 0 1) x) = gaussianPDFReal 0 1 x := by
  rw [standardGaussianProfile,ite_eq_left (cdf_gaussianReal_mem_Ioo 0 one_ne_zero x),
    gaussianQuantile_cdf 0 one_ne_zero]

@[simp] theorem standardGaussianProfile_zero : standardGaussianProfile 0 = 0 := by
  simp [standardGaussianProfile]

@[simp] theorem standardGaussianProfile_one : standardGaussianProfile 1 = 0 := by
  simp [standardGaussianProfile]

/-- The midpoint value uses variance one, not Bamler's variance-two CDF convention. -/
theorem standardGaussianProfile_half :
    standardGaussianProfile (1/2) = (Real.sqrt (2*Real.pi))⁻¹ := by
  have h := standardGaussianProfile_cdf 0
  rw [cdf_gaussianReal_zero_zero one_ne_zero] at h
  simpa [gaussianPDFReal] using h

/-- Positivity on the exact interior domain. -/
theorem standardGaussianProfile_pos {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) :
    0 < standardGaussianProfile a := by
  rw [standardGaussianProfile,ite_eq_left ha]
  exact gaussianPDFReal_pos 0 1 _ one_ne_zero

/-- The profile's first derivative is the negative actual quantile. -/
theorem hasDerivAt_standardGaussianProfile {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt standardGaussianProfile (-gaussianQuantile 0 1 a) a := by
  have h := (hasDerivAt_gaussianPDFReal 0 1 (gaussianQuantile 0 1 a)).comp a
    (hasDerivAt_gaussianQuantile 0 one_ne_zero ha)
  have hp := (gaussianPDFReal_pos 0 1 (gaussianQuantile 0 1 a) one_ne_zero).ne'
  have hd : HasDerivAt (fun u => gaussianPDFReal 0 1 (gaussianQuantile 0 1 u))
      (-gaussianQuantile 0 1 a) a := by
    simpa only [Function.comp_def,NNReal.coe_one,sub_zero,div_one,mul_assoc,
      mul_inv_cancel₀ hp,mul_one] using h
  apply hd.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds ha.1 ha.2] with u hu
  exact ite_eq_left hu

/-- The profile derivative has the reciprocal-density derivative on the interior. -/
theorem hasDerivAt_deriv_standardGaussianProfile {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (deriv standardGaussianProfile) (-(standardGaussianProfile a)⁻¹) a := by
  have h : HasDerivAt (fun u => -gaussianQuantile 0 1 u)
      (-(gaussianPDFReal 0 1 (gaussianQuantile 0 1 a))⁻¹) a :=
    (hasDerivAt_gaussianQuantile 0 one_ne_zero ha).neg
  have hd : HasDerivAt (fun u => -gaussianQuantile 0 1 u)
      (-(standardGaussianProfile a)⁻¹) a := by
    simpa only [standardGaussianProfile,ite_eq_left ha] using h
  apply hd.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds ha.1 ha.2] with u hu
  exact (hasDerivAt_standardGaussianProfile hu).deriv

/-- The exact differential identity for the variance-one isoperimetric profile. -/
theorem standardGaussianProfile_mul_deriv2 {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) :
    standardGaussianProfile a * deriv (deriv standardGaussianProfile) a = -1 := by
  rw [(hasDerivAt_deriv_standardGaussianProfile ha).deriv,mul_neg,
    mul_inv_cancel₀ (standardGaussianProfile_pos ha).ne']

/-- Reflection symmetry, including endpoints and the chosen zero values outside [0,1]. -/
theorem standardGaussianProfile_one_sub (a : ℝ) :
    standardGaussianProfile (1-a) = standardGaussianProfile a := by
  by_cases ha : a ∈ Ioo (0 : ℝ) 1
  · have hb : 1-a ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ha.2],by linarith [ha.1]⟩
    rw [standardGaussianProfile,standardGaussianProfile,ite_eq_left ha,ite_eq_left hb,
      gaussianQuantile_zero_one_sub one_ne_zero ha,gaussianPDFReal_zero_neg]
  · have hb : 1-a ∉ Ioo (0 : ℝ) 1 := by
      intro hb
      apply ha
      exact ⟨by linarith [hb.2],by linarith [hb.1]⟩
    simp only [standardGaussianProfile,ite_eq_right ha,ite_eq_right hb]

/-- The chosen endpoint values extend the actual profile continuously to the closed interval. -/
theorem continuousOn_standardGaussianProfile :
    ContinuousOn standardGaussianProfile (Icc (0 : ℝ) 1) := by
  intro a ha
  by_cases h0 : a = 0
  · subst a
    have h : ContinuousWithinAt standardGaussianProfile (Ioi 0) 0 := by
      rw [ContinuousWithinAt,standardGaussianProfile_zero]
      apply (tendsto_gaussianPDFReal_standard_atBot.comp
        (tendsto_gaussianQuantile_zero 0 one_ne_zero)).congr'
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with u hu
      exact (ite_eq_left hu).symm
    exact (continuousWithinAt_Ioi_iff_Ici.mp h).mono (fun x hx => hx.1)
  by_cases h1 : a = 1
  · subst a
    have h : ContinuousWithinAt standardGaussianProfile (Iio 1) 1 := by
      rw [ContinuousWithinAt,standardGaussianProfile_one]
      apply (tendsto_gaussianPDFReal_standard_atTop.comp
        (tendsto_gaussianQuantile_one 0 one_ne_zero)).congr'
      filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with u hu
      exact (ite_eq_left hu).symm
    exact (continuousWithinAt_Iio_iff_Iic.mp h).mono (fun x hx => hx.2)
  exact (hasDerivAt_standardGaussianProfile
    ⟨lt_of_le_of_ne ha.1 (Ne.symm h0),lt_of_le_of_ne ha.2 h1⟩).continuousAt.continuousWithinAt

end ProbabilityTheory
