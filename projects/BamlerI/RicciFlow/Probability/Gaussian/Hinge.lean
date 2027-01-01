/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Probability.Gaussian.Profile
import RicciFlow.MeasureTheory.Integral.Hinge
import Mathlib.Analysis.Convex.Deriv

/-!
# Actual Gaussian hinge expectations and profile set bounds

Closed-domain profile concavity, exact Gaussian tail integrals and positive
variance scaling. Every measurable-set profile bound implies all hinge bounds.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal NNReal

namespace ProbabilityTheory

/-- Concavity of the actual standard Gaussian profile on its closed probability domain. -/
theorem concaveOn_standardGaussianProfile :
    ConcaveOn ℝ (Icc (0 : ℝ) 1) standardGaussianProfile := by
  apply concaveOn_of_deriv2_nonpos (convex_Icc _ _) continuousOn_standardGaussianProfile
  · intro a ha
    exact (hasDerivAt_standardGaussianProfile
      (by simpa only [interior_Icc] using ha)).differentiableAt.differentiableWithinAt
  · intro a ha
    exact (hasDerivAt_deriv_standardGaussianProfile
      (by simpa only [interior_Icc] using ha)).differentiableAt.differentiableWithinAt
  · intro a ha
    have hai : a ∈ Ioo (0 : ℝ) 1 := by simpa only [interior_Icc] using ha
    simp only [Function.iterate_succ_apply,Function.iterate_zero,Function.id_def,
      (hasDerivAt_deriv_standardGaussianProfile hai).deriv]
    exact neg_nonpos.mpr (inv_nonneg.mpr (standardGaussianProfile_pos hai).le)

/-- An actual interior Gaussian tangent supports the profile on the full closed interval. -/
theorem standardGaussianProfile_le_tangent {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Ioo (0 : ℝ) 1) :
    standardGaussianProfile a ≤ standardGaussianProfile b - gaussianQuantile 0 1 b * (a - b) := by
  have hbI : b ∈ Icc (0 : ℝ) 1 := ⟨hb.1.le,hb.2.le⟩
  rcases lt_trichotomy a b with hab | rfl | hba
  · have h := concaveOn_standardGaussianProfile.le_slope_of_hasDerivAt ha hbI hab
      (hasDerivAt_standardGaussianProfile hb)
    rw [slope_def_field] at h
    have hh := (le_div_iff₀ (sub_pos.mpr hab)).mp h
    nlinarith
  · simp
  · have h := concaveOn_standardGaussianProfile.slope_le_of_hasDerivAt hbI ha hba
      (hasDerivAt_standardGaussianProfile hb)
    rw [slope_def_field] at h
    have hh := (div_le_iff₀ (sub_pos.mpr hba)).mp h
    nlinarith

/-- The Gaussian profile's linear perturbation is maximized at the actual upper-tail probability. -/
theorem standardGaussianProfile_sub_mul_le {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    standardGaussianProfile a - t * a ≤
      gaussianPDFReal 0 1 t - t * (1 - cdf (gaussianReal 0 1) t) := by
  have hb := cdf_gaussianReal_mem_Ioo 0 (v := 1) one_ne_zero (-t)
  have h := standardGaussianProfile_le_tangent ha hb
  rw [standardGaussianProfile_cdf,gaussianQuantile_cdf 0 one_ne_zero,
    gaussianPDFReal_zero_neg,cdf_gaussianReal_zero_neg one_ne_zero] at h
  nlinarith

/-- The first-moment density is integrable against Lebesgue measure. -/
theorem integrable_mul_gaussianPDFReal_standard :
    Integrable (fun x : ℝ => x * gaussianPDFReal 0 1 x) := by
  have h := (integrable_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1/2)).const_mul
    (Real.sqrt (2 * Real.pi))⁻¹
  convert h using 1
  funext x
  simp only [gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero]
  rw [show - x^2 / 2 = -(1/2 : ℝ) * x^2 by ring]
  ring

/-- The exact first moment of the actual standard Gaussian density above any threshold. -/
theorem integral_mul_gaussianPDFReal_standard_Ioi (t : ℝ) :
    (∫ x in Ioi t, x * gaussianPDFReal 0 1 x) = gaussianPDFReal 0 1 t := by
  have hd (x : ℝ) : HasDerivAt (fun y => -gaussianPDFReal 0 1 y)
      (x * gaussianPDFReal 0 1 x) x := by
    have h : HasDerivAt (fun y => -gaussianPDFReal 0 1 y)
        (-(-((x - 0)/(1 : ℝ≥0)) * gaussianPDFReal 0 1 x)) x :=
      (hasDerivAt_gaussianPDFReal 0 1 x).neg
    simpa only [NNReal.coe_one,sub_zero,div_one,neg_mul,neg_neg] using h
  have hn : Tendsto (fun y => -gaussianPDFReal 0 1 y) atTop (𝓝 (-0 : ℝ)) :=
    tendsto_gaussianPDFReal_standard_atTop.neg
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := t) (fun x _ => hd x)
    integrable_mul_gaussianPDFReal_standard.integrableOn hn
  simpa only [neg_zero,sub_neg_eq_add,zero_add] using h

/-- The actual standard Gaussian upper tail has probability one minus its CDF. -/
theorem integral_gaussianPDFReal_standard_Ioi (t : ℝ) :
    (∫ x in Ioi t, gaussianPDFReal 0 1 x) = 1 - cdf (gaussianReal 0 1) t := by
  have hd (x : ℝ) := hasDerivAt_cdf_gaussianReal 0 (v := 1) one_ne_zero x
  exact integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _ => hd x)
    (integrable_gaussianPDFReal 0 1).integrableOn (tendsto_cdf_atTop (gaussianReal 0 1))



/-- Exact actual Gaussian hinge expectation; no assumed tail formula. -/
theorem integral_hinge_standardGaussian (t : ℝ) :
    (∫ x, max (x - t) 0 ∂gaussianReal 0 1) =
      gaussianPDFReal 0 1 t - t * (1 - cdf (gaussianReal 0 1) t) := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have he : (fun x => gaussianPDFReal 0 1 x • max (x - t) 0) =
      (Ioi t).indicator (fun x => x * gaussianPDFReal 0 1 x - t * gaussianPDFReal 0 1 x) := by
    funext x
    by_cases hx : t < x
    · simp only [indicator_of_mem (mem_Ioi.mpr hx),smul_eq_mul,max_eq_left (sub_nonneg.mpr hx.le)]
      ring
    · simp only [indicator_of_notMem (show x ∉ Ioi t from hx),smul_eq_mul,
        max_eq_right (sub_nonpos.mpr (le_of_not_gt hx)),mul_zero]
  rw [he,integral_indicator measurableSet_Ioi,
    integral_sub integrable_mul_gaussianPDFReal_standard.integrableOn
      ((integrable_gaussianPDFReal 0 1).const_mul t).integrableOn,
    integral_const_mul,integral_mul_gaussianPDFReal_standard_Ioi,
    integral_gaussianPDFReal_standard_Ioi]

/-- Exact hinge expectation under the actual centered Gaussian of positive standard deviation. -/
theorem integral_hinge_gaussian_scale {σ : ℝ} (hσ : 0 < σ) (t : ℝ) :
    (∫ x, max (x - t) 0 ∂gaussianReal 0 (NNReal.mk (σ^2) (sq_nonneg σ))) =
      σ * (gaussianPDFReal 0 1 (t/σ) - (t/σ) * (1 - cdf (gaussianReal 0 1) (t/σ))) := by
  have hm : (gaussianReal 0 1).map (fun x => σ * x) =
      gaussianReal 0 (NNReal.mk (σ^2) (sq_nonneg σ)) := by
    simpa only [mul_zero,mul_one] using gaussianReal_map_const_mul (μ := 0) (v := 1) σ
  rw [← hm,integral_map (by fun_prop) (by fun_prop)]
  have he (x : ℝ) : max (σ * x - t) 0 = σ * max (x - t/σ) 0 := by
    have ht : σ * (t/σ) = t := mul_div_cancel₀ t hσ.ne'
    by_cases hx : 0 ≤ x - t/σ
    · rw [max_eq_left hx,max_eq_left (by nlinarith : 0 ≤ σ * x - t)]
      nlinarith
    · rw [max_eq_right (le_of_not_ge hx),
        max_eq_right (by nlinarith : σ * x - t ≤ 0),mul_zero]
  simp_rw [he]
  rw [integral_const_mul,integral_hinge_standardGaussian]

/-- Every profile perturbation is bounded by the actual Gaussian hinge expectation. -/
theorem gaussianProfile_sub_mul_le_integral_hinge {σ : ℝ} (hσ : 0 < σ) (t : ℝ)
    {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    σ * standardGaussianProfile a - t * a ≤
      ∫ x, max (x - t) 0 ∂gaussianReal 0 (NNReal.mk (σ^2) (sq_nonneg σ)) := by
  rw [integral_hinge_gaussian_scale hσ]
  have h := mul_le_mul_of_nonneg_left (standardGaussianProfile_sub_mul_le ha (t/σ)) hσ.le
  have ht : σ * (t/σ) = t := mul_div_cancel₀ t hσ.ne'
  calc
    _ = σ * (standardGaussianProfile a - (t/σ) * a) := by
      rw [mul_sub,← mul_assoc,ht]
    _ ≤ _ := h

/-- Measurable-set Gaussian profile bounds imply every actual Gaussian hinge comparison. -/
theorem integral_hinge_le_gaussian_of_set_bound
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {q : Ω → ℝ} (hm : Measurable q) (hq : Integrable q μ)
    {σ : ℝ} (hσ : 0 < σ)
    (hset : ∀ A : Set Ω, MeasurableSet A →
      (∫ x in A, q x ∂μ) ≤ σ * standardGaussianProfile (μ.real A)) (t : ℝ) :
    (∫ x, max (q x - t) 0 ∂μ) ≤
      ∫ x, max (x - t) 0 ∂gaussianReal 0 (NNReal.mk (σ^2) (sq_nonneg σ)) := by
  rw [integral_hinge_eq hm hq]
  exact (sub_le_sub_right (hset {x | t < q x}
    (measurableSet_lt measurable_const hm)) _).trans
      (gaussianProfile_sub_mul_le_integral_hinge hσ t
        ⟨measureReal_nonneg,measureReal_le_one⟩)

end ProbabilityTheory
