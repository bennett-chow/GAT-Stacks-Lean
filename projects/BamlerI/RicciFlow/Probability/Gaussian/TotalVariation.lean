/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.ProbabilityMeasure.TotalVariation
import RicciFlow.Probability.Gaussian.IntervalMass

/-!
# Exact total variation between translated Gaussian probabilities

The common variance is strictly positive. The perpendicular bisector is a
maximizing measurable half-line. The formula includes coincident means.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-- Translation of the canonical Gaussian CDF, including zero variance. -/
theorem cdf_gaussianReal_eq_centered (m : ℝ) (v : ℝ≥0) (x : ℝ) :
    cdf (gaussianReal m v) x = cdf (gaussianReal 0 v) (x-m) := by
  have he : gaussianReal m v = (gaussianReal 0 v).map (fun z => z+m) := by
    simpa only [zero_add] using (gaussianReal_map_add_const (μ := 0) (v := v) m).symm
  rw [he, cdf_eq_real, cdf_eq_real, Measure.real, Measure.real,
    Measure.map_apply (by fun_prop) measurableSet_Iic]
  congr 2
  ext z
  simp only [mem_preimage, mem_Iic]
  constructor <;> intro hz <;> linarith

private theorem totalVariationDist_gaussianReal_of_le
    {m n : ℝ} (hmn : m ≤ n) {v : ℝ≥0} (hv : v ≠ 0) :
    ProbabilityMeasure.totalVariationDist
      (gaussianReal m v).toProbabilityMeasure (gaussianReal n v).toProbabilityMeasure =
      2*cdf (gaussianReal 0 v) ((n-m)/2)-1 := by
  rw [ProbabilityMeasure.totalVariationDist_eq_half_integral_abs_sub
    (gaussianReal m v).toProbabilityMeasure (gaussianReal n v).toProbabilityMeasure
    (integrable_gaussianPDFReal m v) (integrable_gaussianPDFReal n v)
    (Eventually.of_forall (gaussianPDFReal_nonneg m v))
    (Eventually.of_forall (gaussianPDFReal_nonneg n v))
    (gaussianReal_of_var_ne_zero m hv) (gaussianReal_of_var_ne_zero n hv)]
  have hz : ∫ z, (gaussianPDFReal m v z - gaussianPDFReal n v z) = 0 := by
    rw [integral_sub (integrable_gaussianPDFReal m v) (integrable_gaussianPDFReal n v),
      integral_gaussianPDFReal_eq_one m hv, integral_gaussianPDFReal_eq_one n hv, sub_self]
  have hcomp (z : ℝ) (h : (z-m)^2 ≤ (z-n)^2) :
      gaussianPDFReal n v z ≤ gaussianPDFReal m v z := by
    simpa only [gaussianPDFReal, sub_zero] using
      gaussianPDFReal_zero_le_of_sq_le v h
  have hcomp' (z : ℝ) (h : (z-n)^2 ≤ (z-m)^2) :
      gaussianPDFReal m v z ≤ gaussianPDFReal n v z := by
    simpa only [gaussianPDFReal, sub_zero] using
      gaussianPDFReal_zero_le_of_sq_le v h
  rw [half_integral_abs_eq_setIntegral_of_sign
    (f := fun z => gaussianPDFReal m v z-gaussianPDFReal n v z)
    ((integrable_gaussianPDFReal m v).sub (integrable_gaussianPDFReal n v)) hz
    (measurableSet_Iic (a := (m+n)/2))]
  · rw [integral_sub (integrable_gaussianPDFReal m v).integrableOn
      (integrable_gaussianPDFReal n v).integrableOn,
      ← cdf_gaussianReal_eq_integral m hv,
      ← cdf_gaussianReal_eq_integral n hv,
      cdf_gaussianReal_eq_centered m v, cdf_gaussianReal_eq_centered n v,
      show (m+n)/2-m=(n-m)/2 by ring,
      show (m+n)/2-n= -((n-m)/2) by ring, cdf_gaussianReal_zero_neg hv]
    ring
  · filter_upwards [ae_restrict_mem measurableSet_Iic] with z hz
    apply sub_nonneg.mpr
    apply hcomp
    change z ≤ (m+n)/2 at hz
    nlinarith
  · filter_upwards [ae_restrict_mem measurableSet_Iic.compl] with z hz
    apply sub_nonpos.mpr
    apply hcomp'
    change ¬ z ≤ (m+n)/2 at hz
    nlinarith

/-- Exact probability TV for arbitrary means and a common positive variance. -/
theorem totalVariationDist_gaussianReal
    (m n : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    ProbabilityMeasure.totalVariationDist
      (gaussianReal m v).toProbabilityMeasure (gaussianReal n v).toProbabilityMeasure =
      2*cdf (gaussianReal 0 v) (|m-n|/2)-1 := by
  rcases le_total m n with h | h
  · rw [totalVariationDist_gaussianReal_of_le h hv, abs_of_nonpos (sub_nonpos.mpr h)]
    rw [neg_sub]
  · rw [ProbabilityMeasure.totalVariationDist_comm,
      totalVariationDist_gaussianReal_of_le h hv, abs_of_nonneg (sub_nonneg.mpr h)]

/-- Positive-variance normalization of the centered Gaussian CDF. -/
theorem cdf_gaussianReal_zero_eq_standard {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) :
    cdf (gaussianReal 0 v) x =
      cdf (gaussianReal 0 1) (x/Real.sqrt (v : ℝ)) := by
  have hp : 0 < (v : ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr hv)
  have hs : 0 < Real.sqrt (v : ℝ) := Real.sqrt_pos.mpr hp
  have he : NNReal.mk ((Real.sqrt (v : ℝ))^2) (sq_nonneg _) = v := by
    ext
    exact Real.sq_sqrt hp.le
  have hh := cdf_gaussianReal_pos_scale 0 1 hs (x/Real.sqrt (v : ℝ))
  simpa only [mul_zero, he, mul_one, mul_div_cancel₀ _ hs.ne'] using hh

/-- The exact translated-Gaussian TV formula in variance-one CDF conventions. -/
theorem totalVariationDist_gaussianReal_eq_standard
    (m n : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    ProbabilityMeasure.totalVariationDist
      (gaussianReal m v).toProbabilityMeasure (gaussianReal n v).toProbabilityMeasure =
      2*cdf (gaussianReal 0 1) (|m-n|/(2*Real.sqrt (v : ℝ)))-1 := by
  rw [totalVariationDist_gaussianReal m n hv, cdf_gaussianReal_zero_eq_standard hv, div_div]

/-- No smaller linear coefficient bounds every positive translated-Gaussian displacement. -/
theorem gaussian_totalVariation_linear_coefficient_le
    {v : ℝ≥0} (hv : v ≠ 0) {C : ℝ}
    (hC : ∀ d : ℝ, 0 < d →
      ProbabilityMeasure.totalVariationDist (gaussianReal 0 v).toProbabilityMeasure
        (gaussianReal d v).toProbabilityMeasure ≤ C*d) :
    1/(Real.sqrt (2*Real.pi)*Real.sqrt (v : ℝ)) ≤ C := by
  let f : ℝ → ℝ := fun d => 2*cdf (gaussianReal 0 1) (d/(2*Real.sqrt (v : ℝ)))-1
  have hf : HasDerivAt f (1/(Real.sqrt (2*Real.pi)*Real.sqrt (v : ℝ))) 0 :=
    hasDerivAt_gaussian_centered_profile_zero _
  have hf0 : f 0 = 0 := by
    simp only [f,zero_div,cdf_gaussianReal_zero_zero one_ne_zero]
    norm_num
  have hfilter : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] (0 : ℝ) :=
    nhdsWithin_mono 0 (fun z hz => show z ≠ 0 from (show 0 < z from hz).ne')
  apply le_of_tendsto (hf.tendsto_slope_zero.mono_left hfilter)
  filter_upwards [self_mem_nhdsWithin] with d hd
  have hd' : 0 < d := hd
  have hh := hC d hd'
  rw [totalVariationDist_gaussianReal_eq_standard 0 d hv, zero_sub,abs_neg,
    abs_of_pos hd'] at hh
  rw [zero_add,hf0,sub_zero,smul_eq_mul]
  have h : f d ≤ C*d := hh
  calc
    _ = f d/d := by ring
    _ ≤ C := (div_le_iff₀ hd').mpr h
end ProbabilityTheory
