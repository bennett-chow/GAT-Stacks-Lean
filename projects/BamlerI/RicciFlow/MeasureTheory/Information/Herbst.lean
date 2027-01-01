/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex - assisted)
-/
import Mathlib.Probability.Moments.MGFAnalytic
import RicciFlow.MeasureTheory.Information.ExponentialVolume
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.Deriv.MeanValue
/-!
# Herbst and conditional means

A scalar logarithmic derivative inequality is integrated through its genuine
zero - parameter limit. Applied to the actual cumulant - generating function, it
yields centered exponential bounds for all real parameters. Conditional Jensen
then bounds means on positive - mass sets, including full - mass sets.
-/

set_option autoImplicit false
open Set Filter MeasureTheory Real
open scoped Topology
noncomputable section
namespace ProbabilityTheory
/-- The scalar Herbst differential inequality, with the genuine derivative at
zero supplying the missing endpoint of the logarithmic quotient. -/
theorem quadratic_bound_of_logarithmic_derivative
    {L : ℝ → ℝ} (hL : Differentiable ℝ L) (h0 : L 0 = 0) {c : ℝ}
    (hd : ∀ r, 0 < r → r * deriv L r - L r ≤ c * r ^ 2) {r : ℝ} (hr : 0 ≤ r) :
    L r ≤ r * deriv L 0 + c * r ^ 2 := by
  have hds : Continuous (dslope L 0) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    by_cases hz : z = 0
    · subst z
      exact continuousAt_dslope_same.mpr (hL 0)
    · exact (continuousAt_dslope_of_ne hz).mpr (hL z).continuousAt
  have hder (z : ℝ) (hz : 0 < z) :
      HasDerivAt (fun q => dslope L 0 q - c * q)
        ((deriv L z * z - L z)/z ^ 2 - c) z := by
    have h := ((hL z).hasDerivAt.div (hasDerivAt_id z) hz.ne').sub
      ((hasDerivAt_id z).const_mul c)
    simp only [id_eq, mul_one] at h
    apply h.congr_of_eventuallyEq
    filter_upwards [isOpen_ne.mem_nhds hz.ne'] with q hq
    simp only [dslope_of_ne L hq, slope_def_field, h0, sub_zero, Pi.sub_apply, Pi.div_apply, id_eq]
  have hanti : AntitoneOn (fun q => dslope L 0 q - c * q) (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (hds.sub (continuous_const.mul continuous_id)).continuousOn
    · intro z hz
      rw [interior_Ici] at hz
      exact (hder z hz).differentiableAt.differentiableWithinAt
    · intro z hz
      rw [interior_Ici] at hz
      change deriv (fun q => dslope L 0 q - c * q) z ≤ 0
      rw [(hder z hz).deriv]
      have hz' : 0 < z := hz
      have hh : (deriv L z * z - L z)/z ^ 2 ≤ c :=
        (div_le_iff₀ (sq_pos_of_pos hz')).mpr (by nlinarith [hd z hz'])
      nlinarith
  rcases hr.eq_or_lt with he | hp
  · subst r
    simp [h0]
  · have hh := hanti (by simp) hr hr
    simp only [dslope_same, mul_zero, sub_zero, dslope_of_ne L hp.ne',
      slope_def_field, h0, sub_zero] at hh
    have hh' := mul_le_mul_of_nonneg_right hh hp.le
    have hr0 : r ≠ 0 := hp.ne'
    field_simp [hr0] at hh'
    nlinarith

/-- The two - sided scalar Herbst inequality also covers negative parameters and zero. -/
theorem quadratic_bound_of_logarithmic_derivative_all
    {L : ℝ → ℝ} (hL : Differentiable ℝ L) (h0 : L 0 = 0) {c : ℝ}
    (hd : ∀ r, r * deriv L r - L r ≤ c * r ^ 2) (r : ℝ) :
    L r ≤ r * deriv L 0 + c * r ^ 2 := by
  by_cases hr : 0 ≤ r
  · exact quadratic_bound_of_logarithmic_derivative hL h0 (fun z _ => hd z) hr
  · have hn (z : ℝ) : deriv (fun q => L (-q)) z = -deriv L (-z) := by
      simpa only [mul_neg_one, Function.comp_def] using
        ((hL (-z)).hasDerivAt.comp z (hasDerivAt_neg z)).deriv
    have hLn : Differentiable ℝ (fun q => L (-q)) := hL.comp differentiable_neg
    have hh := quadratic_bound_of_logarithmic_derivative hLn
      (by simpa using h0) (c := c) (r := -r)
      (fun z _ => by rw [hn]; nlinarith [hd (-z)])
      (by linarith : 0 ≤ -r)
    simp only [hn, neg_neg, neg_zero] at hh
    nlinarith

/-- A true exponential entropy bound gives a centered exponential moment bound.
All exponential moments are integrable; no abstract replacement for the MGF is used. -/
theorem mgf_centered_le_of_exponential_entropy_bound
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → ℝ) (hX : ∀ r : ℝ, Integrable (fun ω => Real.exp (r * X ω)) μ)
    {c : ℝ}
    (hent : ∀ r : ℝ,
      r * (∫ ω, X ω * Real.exp (r * X ω) ∂μ) - mgf X μ r * Real.log (mgf X μ r) ≤
        c * r ^ 2 * mgf X μ r) (r : ℝ) :
    (∫ ω, Real.exp (r * (X ω - ∫ z, X z ∂μ)) ∂μ) ≤ Real.exp (c * r ^ 2) := by
  have hset : integrableExpSet X μ = univ := by ext q; simp [integrableExpSet, hX]
  have hi (q : ℝ) : q ∈ interior (integrableExpSet X μ) := by simp [hset]
  have hL : Differentiable ℝ (cgf X μ) := fun q => (analyticAt_cgf (hi q)).differentiableAt
  have hd (q : ℝ) : q * deriv (cgf X μ) q - cgf X μ q ≤ c * q ^ 2 := by
    rw [deriv_cgf (hi q)]
    have hpos := mgf_pos (hX q)
    have hh : (q * (∫ ω, X ω * Real.exp (q * X ω) ∂μ)) / mgf X μ q ≤
        c * q ^ 2 + Real.log (mgf X μ q) := (div_le_iff₀ hpos).mpr (by nlinarith [hent q])
    dsimp only [cgf]
    rw [← mul_div_assoc]
    linarith
  have hb := quadratic_bound_of_logarithmic_derivative_all hL cgf_zero hd r
  rw [deriv_cgf_zero (hi 0), probReal_univ, div_one] at hb
  have he : (∫ ω, Real.exp (r * (X ω - ∫ z, X z ∂μ)) ∂μ) =
      Real.exp (cgf X μ r - r * (∫ z, X z ∂μ)) := by
    simp_rw [mul_sub, Real.exp_sub]
    rw [integral_div]
    rw [cgf, Real.exp_log (mgf_pos (hX r))]
    rfl
  rw [he]
  apply Real.exp_le_exp.mpr
  linarith

/-- A centered Gaussian MGF bound controls the mean on every positive - mass set.
Full - mass sets and zero conditional mean difference are retained. -/
theorem abs_setIntegral_div_sub_integral_le_of_mgf_bound
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → ℝ) (hX : Integrable X μ)
    (he : ∀ r : ℝ, Integrable (fun ω => Real.exp (r * (X ω - ∫ z, X z ∂μ))) μ)
    {c : ℝ} (hc : 0 < c)
    (hb : ∀ r : ℝ, (∫ ω, Real.exp (r * (X ω - ∫ z, X z ∂μ)) ∂μ) ≤ Real.exp (c * r ^ 2))
    {A : Set Ω} (hA : 0 < μ.real A) :
    |(∫ ω in A, X ω ∂μ) / μ.real A - ∫ ω, X ω ∂μ| ≤
      2 * Real.sqrt (c * Real.log (1 / μ.real A)) := by
  let d := (∫ ω in A, X ω ∂μ) / μ.real A - ∫ ω, X ω ∂μ
  have hlin (r : ℝ) : Real.log (μ.real A) + r * d ≤ c * r ^ 2 := by
    have hj := mul_exp_setIntegral_div_le_setIntegral_exp
      ((hX.sub (integrable_const (∫ z, X z ∂μ))).const_mul r).integrableOn
      (he r).integrableOn hA
    have hm := setIntegral_le_integral (s := A) (he r)
      (Eventually.of_forall (fun ω => (Real.exp_pos _).le))
    have hh := hj.trans (hm.trans (hb r))
    have hi : (∫ ω in A, r * (X ω - ∫ z, X z ∂μ) ∂μ) / μ.real A = r * d := by
      rw [integral_const_mul, integral_sub hX.integrableOn (integrable_const _),
        integral_const, measureReal_restrict_apply_univ, smul_eq_mul]
      dsimp only [d]
      field_simp [hA.ne']
    simp only [Pi.sub_apply] at hh
    rw [hi] at hh
    have hl := Real.log_le_log (mul_pos hA (Real.exp_pos _)) hh
    simpa only [Real.log_mul hA.ne' (Real.exp_pos _).ne', Real.log_exp] using hl
  have hm : 0 ≤ Real.log (1 / μ.real A) := by
    apply Real.log_nonneg
    exact (le_div_iff₀ hA).mpr (by rw [one_mul]; exact measureReal_le_one)
  have hq := hlin (d/(2 * c))
  have hcn : c ≠ 0 := hc.ne'
  have hs : d ^ 2 ≤ 4 * c * Real.log (1 / μ.real A) := by
    rw [one_div, Real.log_inv]
    field_simp [hcn] at hq
    nlinarith [mul_pos hc hc]
  have hsq := Real.sq_sqrt (mul_nonneg hc.le hm)
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs]
  change d ^ 2 ≤ _
  nlinarith


/-- Uniform perturbations change the centered exponential integral by a controlled
multiplicative factor. The two contributions come from the test and its mean. -/
theorem centered_exp_integral_le_of_uniform_sub_le
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f h : Ω → ℝ} (hf : Integrable f μ) (hh : Integrable h μ)
    {δ : ℝ} (hδ : ∀ y, |f y - h y| ≤ δ) (ℓ : ℝ)
    (he : Integrable (fun y => Real.exp (ℓ * (h y - ∫ z, h z ∂μ))) μ) :
    (∫ y, Real.exp (ℓ * (f y - ∫ z, f z ∂μ)) ∂μ) ≤
      Real.exp (2 * |ℓ| * δ) * (∫ y, Real.exp (ℓ * (h y - ∫ z, h z ∂μ)) ∂μ) := by
  have hm : |(∫ z, f z ∂μ)-(∫ z, h z ∂μ)| ≤ δ := by
    have h := norm_integral_le_of_norm_le_const (μ := μ)
      (Eventually.of_forall (fun y => show ‖f y - h y‖ ≤ δ by
        simpa only [Real.norm_eq_abs] using hδ y))
    rw [integral_sub hf hh] at h
    simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using h
  rw [← integral_const_mul]
  apply integral_mono_of_nonneg (Eventually.of_forall (fun y => (Real.exp_pos _).le))
    (he.const_mul _)
  filter_upwards with y
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hd : |(f y - ∫ z, f z ∂μ)-(h y - ∫ z, h z ∂μ)| ≤ 2 * δ := by
    apply abs_le.mpr
    constructor <;> linarith [(abs_le.mp (hδ y)).1,(abs_le.mp (hδ y)).2,
      (abs_le.mp hm).1,(abs_le.mp hm).2]
  have hp := mul_le_mul_of_nonneg_left hd (abs_nonneg ℓ)
  have ha := le_abs_self (ℓ * ((f y - ∫ z, f z ∂μ)-(h y - ∫ z, h z ∂μ)))
  rw [abs_mul] at ha
  nlinarith


end ProbabilityTheory
