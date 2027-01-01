/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Probability.CDF
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Actual Gaussian CDF, density calculus and normalization

The nondegenerate CDF is strictly increasing onto (0,1). Positive dilation
includes zero variance; the explicit variance-two bridge records Bamler
arXiv:2008.07093v3 versus the integrated variance-one blueprint convention.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal NNReal

namespace ProbabilityTheory

/-- The canonical Gaussian CDF is its actual density integral. -/
theorem cdf_gaussianReal_eq_integral (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) :
    cdf (gaussianReal m v) x = ∫ y in Iic x, gaussianPDFReal m v y := by
  rw [cdf_eq_real,Measure.real,gaussianReal_apply_eq_integral m hv]
  exact ENNReal.toReal_ofReal (integral_nonneg (fun y => gaussianPDFReal_nonneg m v y))

/-- Continuous Gaussian density, including the degenerate zero density at variance zero. -/
theorem continuous_gaussianPDFReal (m : ℝ) (v : ℝ≥0) : Continuous (gaussianPDFReal m v) := by
  unfold gaussianPDFReal
  fun_prop

/-- The actual Gaussian CDF has the actual density as derivative. -/
theorem hasDerivAt_cdf_gaussianReal (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) :
    HasDerivAt (cdf (gaussianReal m v)) (gaussianPDFReal m v x) x := by
  have hc := continuous_gaussianPDFReal m v
  have hi := integrable_gaussianPDFReal m v
  have he (z : ℝ) : cdf (gaussianReal m v) z = cdf (gaussianReal m v) 0 +
      ∫ y in (0 : ℝ)..z, gaussianPDFReal m v y := by
    rw [cdf_gaussianReal_eq_integral m hv,cdf_gaussianReal_eq_integral m hv,
      ← intervalIntegral.integral_Iic_sub_Iic hi.integrableOn hi.integrableOn]
    ring
  have hd := (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_add
      (cdf (gaussianReal m v) 0)
  exact hd.congr_of_eventuallyEq (Filter.Eventually.of_forall he)

/-- Nondegenerate Gaussian CDFs are continuous. -/
theorem continuous_cdf_gaussianReal (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    Continuous (cdf (gaussianReal m v)) :=
  continuous_iff_continuousAt.mpr (fun x => (hasDerivAt_cdf_gaussianReal m hv x).continuousAt)

/-- Nondegenerate Gaussian CDFs are strictly increasing. -/
theorem strictMono_cdf_gaussianReal (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    StrictMono (cdf (gaussianReal m v)) :=
  strictMono_of_hasDerivAt_pos (hasDerivAt_cdf_gaussianReal m hv)
    (fun x => gaussianPDFReal_pos m v x hv)

/-- Every finite Gaussian CDF value lies strictly between zero and one. -/
theorem cdf_gaussianReal_mem_Ioo (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) :
    cdf (gaussianReal m v) x ∈ Ioo (0 : ℝ) 1 := by
  have hm := strictMono_cdf_gaussianReal m hv
  exact ⟨(cdf_nonneg (gaussianReal m v) (x-1)).trans_lt (hm (by linarith)),
    (hm (by linarith : x < x+1)).trans_le (cdf_le_one _ _)⟩

/-- The range of a nondegenerate Gaussian CDF is exactly the open unit interval. -/
theorem range_cdf_gaussianReal (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    Set.range (cdf (gaussianReal m v)) = Ioo (0 : ℝ) 1 := by
  apply Subset.antisymm
  · rintro _ ⟨x,rfl⟩
    exact cdf_gaussianReal_mem_Ioo m hv x
  · intro a ha
    obtain ⟨x,hx⟩ := ((tendsto_cdf_atBot (gaussianReal m v)).eventually
      (gt_mem_nhds ha.1)).exists
    obtain ⟨y,hy⟩ := ((tendsto_cdf_atTop (gaussianReal m v)).eventually
      (lt_mem_nhds ha.2)).exists
    exact intermediate_value_univ x y (continuous_cdf_gaussianReal m hv) ⟨hx.le,hy.le⟩

/-- Symmetry of the centered Gaussian density. -/
theorem gaussianPDFReal_zero_neg (v : ℝ≥0) (x : ℝ) :
    gaussianPDFReal 0 v (-x) = gaussianPDFReal 0 v x := by
  simp [gaussianPDFReal]

/-- Centered nondegenerate Gaussian CDF symmetry, with its actual endpoint mass. -/
theorem cdf_gaussianReal_zero_neg {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) :
    cdf (gaussianReal 0 v) (-x) = 1 - cdf (gaussianReal 0 v) x := by
  let F : ℝ → ℝ := fun y => cdf (gaussianReal 0 v) y + cdf (gaussianReal 0 v) (-y)
  have hd (y : ℝ) : HasDerivAt F 0 y := by
    have h : HasDerivAt (fun z => cdf (gaussianReal 0 v) z +
        cdf (gaussianReal 0 v) (-z))
        (gaussianPDFReal 0 v y + gaussianPDFReal 0 v (-y) * (-1)) y :=
      (hasDerivAt_cdf_gaussianReal 0 hv y).add
      ((hasDerivAt_cdf_gaussianReal 0 hv (-y)).comp y (hasDerivAt_id y).neg)
    simpa only [F,Pi.add_apply,Function.comp_def,gaussianPDFReal_zero_neg,
      mul_neg_one,add_neg_cancel] using h
  have he (y : ℝ) : F y = F x := is_const_of_deriv_eq_zero
    (fun z => (hd z).differentiableAt) (fun z => (hd z).deriv) y x
  have hlim : Tendsto F atTop (𝓝 (1+0 : ℝ)) :=
    (tendsto_cdf_atTop (gaussianReal 0 v)).add
      ((tendsto_cdf_atBot (gaussianReal 0 v)).comp tendsto_neg_atTop_atBot)
  have hvx : F x = 1 := tendsto_nhds_unique
    (tendsto_const_nhds.congr (fun y => (he y).symm)) (by simpa using hlim)
  dsimp [F] at hvx
  linarith

/-- The median of the centered Gaussian is exactly zero. -/
theorem cdf_gaussianReal_zero_zero {v : ℝ≥0} (hv : v ≠ 0) :
    cdf (gaussianReal 0 v) 0 = 1/2 := by
  have h := cdf_gaussianReal_zero_neg hv 0
  simp only [neg_zero] at h
  linarith

/-- The actual Gaussian density derivative, valid also for the totalized zero-variance density. -/
theorem hasDerivAt_gaussianPDFReal (m : ℝ) (v : ℝ≥0) (x : ℝ) :
    HasDerivAt (gaussianPDFReal m v) (-((x-m)/(v : ℝ))*gaussianPDFReal m v x) x := by
  have h := (((((hasDerivAt_id x).sub_const m).pow 2).neg.div_const (2*(v : ℝ))).exp).const_mul
    (Real.sqrt (2*Real.pi*(v : ℝ)))⁻¹
  convert h using 1
  · rfl
  · simp only [gaussianPDFReal,Pi.neg_apply,Pi.pow_apply,id_eq,Nat.reduceSub,
      pow_one,Nat.cast_ofNat,mul_one]
    ring

/-- Standard Gaussian density tends to zero at the positive end. -/
theorem tendsto_gaussianPDFReal_standard_atTop :
    Tendsto (gaussianPDFReal 0 1) atTop (𝓝 0) := by
  have hp : Tendsto (fun x : ℝ => x^2 / 2) atTop atTop := by
    simpa only [div_eq_mul_inv,mul_comm] using
      (tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).const_mul_atTop
        (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)
  have he := Real.tendsto_exp_neg_atTop_nhds_zero.comp hp
  have h := he.const_mul (Real.sqrt (2*Real.pi))⁻¹
  simpa only [gaussianPDFReal_def,NNReal.coe_one,mul_one,sub_zero,neg_div,mul_zero,
    Function.comp_def] using h

/-- Standard Gaussian density tends to zero at the negative end. -/
theorem tendsto_gaussianPDFReal_standard_atBot :
    Tendsto (gaussianPDFReal 0 1) atBot (𝓝 0) := by
  simpa only [Function.comp_def,gaussianPDFReal_zero_neg] using
    tendsto_gaussianPDFReal_standard_atTop.comp tendsto_neg_atBot_atTop

/-- Positive dilation transports the actual Gaussian CDF, including degenerate variance. -/
theorem cdf_gaussianReal_pos_scale (m : ℝ) (v : ℝ≥0) {c : ℝ} (hc : 0 < c) (x : ℝ) :
    cdf (gaussianReal (c*m) (NNReal.mk (c^2) (sq_nonneg c)*v)) (c*x) =
      cdf (gaussianReal m v) x := by
  rw [← gaussianReal_map_const_mul,cdf_eq_real,cdf_eq_real,Measure.real,Measure.real,
    Measure.map_apply (by fun_prop) measurableSet_Iic]
  congr 2
  ext y
  simp only [mem_preimage,mem_Iic]
  constructor <;> intro h <;> nlinarith

/-- Explicit conversion from Bamler's variance-two CDF to the blueprint's variance-one CDF. -/
theorem cdf_gaussianReal_two_sqrt_two (x : ℝ) :
    cdf (gaussianReal 0 2) (Real.sqrt 2*x) = cdf (gaussianReal 0 1) x := by
  have hv : NNReal.mk ((Real.sqrt 2)^2) (sq_nonneg (Real.sqrt 2)) = 2 := by
    ext
    exact Real.sq_sqrt (by norm_num)
  simpa only [mul_zero,hv,mul_one] using
    cdf_gaussianReal_pos_scale 0 1 (c := Real.sqrt 2)
      (Real.sqrt_pos.mpr (by norm_num)) x

/-- Density normalization corresponding to the exact variance-two CDF conversion. -/
theorem gaussianPDFReal_two_sqrt_two (x : ℝ) :
    Real.sqrt 2 * gaussianPDFReal 0 2 (Real.sqrt 2*x) = gaussianPDFReal 0 1 x := by
  have hs : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  have hv : NNReal.mk ((Real.sqrt 2)^2) (sq_nonneg (Real.sqrt 2)) = 2 := by
    ext
    exact Real.sq_sqrt (by norm_num)
  have h := gaussianPDFReal_inv_mul (μ := 0) (v := 1) hs (Real.sqrt 2*x)
  simpa only [← mul_assoc,inv_mul_cancel₀ hs,one_mul,abs_of_nonneg (Real.sqrt_nonneg 2),
    mul_zero,hv,mul_one] using h.symm

end ProbabilityTheory
