/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Probability.Gaussian.Profile
import Mathlib.Analysis.Convex.Deriv

/-!
# Sharp Gaussian profile versus Bernoulli variance

ER-GAUSS-profile-product, integrated EntropyRevision iteration136.
I(a) >= sqrt(8/pi) a(1-a) for every a in [0,1]. The CDF-coordinate proof
uses a concave derivative factor and exact endpoint limits. No heat-kernel
existence or pseudolocality input is used.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal NNReal

namespace ProbabilityTheory

private theorem nonneg_of_concave_derivative_factor
    {H G w : ℝ → ℝ} (hG : ConcaveOn ℝ (Ici 0) G) (hG0 : G 0 = 0)
    (hH0 : H 0 = 0) (hd : ∀ y ∈ Ici (0 : ℝ), HasDerivAt H (w y * G y) y)
    (hw : ∀ y ∈ Ici (0 : ℝ), 0 ≤ w y) (hlim : Tendsto H atTop (𝓝 0))
    {x : ℝ} (hx : 0 ≤ x) : 0 ≤ H x := by
  by_cases hx0 : x = 0
  · simp [hx0,hH0]
  have hxp : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
  have hc : ContinuousOn H (Ici 0) := fun y hy => (hd y hy).continuousAt.continuousWithinAt
  by_cases hsign : 0 ≤ G x
  · have hGz (z : ℝ) (hz : z ∈ Icc (0 : ℝ) x) : 0 ≤ G z := by
      have ha : 0 ≤ 1-z/x := sub_nonneg.mpr ((div_le_one hxp).mpr hz.2)
      have hb : 0 ≤ z/x := div_nonneg hz.1 hx
      have h := hG.2 (mem_Ici.mpr (le_refl (0 : ℝ))) (mem_Ici.mpr hx) ha hb (by ring)
      simp only [smul_eq_mul,hG0,mul_zero,zero_add,div_mul_cancel₀ _ hxp.ne'] at h
      exact (mul_nonneg hb hsign).trans h
    have hm : MonotoneOn H (Icc 0 x) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) (hc.mono (fun y hy => hy.1))
      · intro y hy
        exact (hd y (interior_subset hy).1).hasDerivWithinAt
      · intro y hy
        exact mul_nonneg (hw y (interior_subset hy).1) (hGz y (interior_subset hy))
    have h := hm (left_mem_Icc.mpr hx) (right_mem_Icc.mpr hx) hx
    simpa only [hH0] using h
  · have hneg : G x < 0 := lt_of_not_ge hsign
    have hGz (z : ℝ) (hz : x ≤ z) : G z ≤ 0 := by
      have hzp : 0 < z := hxp.trans_le hz
      have ha : 0 ≤ 1-x/z := sub_nonneg.mpr ((div_le_one hzp).mpr hz)
      have hb : 0 < x/z := div_pos hxp hzp
      have h := hG.2 (mem_Ici.mpr (le_refl (0 : ℝ))) (mem_Ici.mpr (hx.trans hz)) ha hb.le (by ring)
      simp only [smul_eq_mul,hG0,mul_zero,zero_add,div_mul_cancel₀ _ hzp.ne'] at h
      have hp := h.trans hneg.le
      nlinarith
    have hm : AntitoneOn H (Ici x) := by
      apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici _) (hc.mono (fun y hy => hx.trans hy))
      · intro y hy
        exact (hd y (hx.trans (interior_subset hy))).hasDerivWithinAt
      · intro y hy
        exact mul_nonpos_of_nonneg_of_nonpos (hw y (hx.trans (interior_subset hy)))
          (hGz y (interior_subset hy))
    apply le_of_tendsto hlim
    filter_upwards [eventually_ge_atTop x] with y hy
    exact hm (mem_Ici.mpr (le_refl x)) (mem_Ici.mpr hy) hy

private theorem gaussian_cdf_product_le_density_nonneg {x : ℝ} (hx : 0 ≤ x) :
    4 * gaussianPDFReal 0 1 0 * cdf (gaussianReal 0 1) x *
      (1-cdf (gaussianReal 0 1) x) ≤ gaussianPDFReal 0 1 x := by
  let φ : ℝ → ℝ := gaussianPDFReal 0 1
  let Φ : ℝ → ℝ := cdf (gaussianReal 0 1)
  let C := φ 0
  let G : ℝ → ℝ := fun y => 4*C*(2*Φ y-1)-y
  let H : ℝ → ℝ := fun y => φ y-4*C*Φ y*(1-Φ y)
  have hφ (y : ℝ) : HasDerivAt φ (-y*φ y) y := by
    simpa only [NNReal.coe_one,sub_zero,div_one] using hasDerivAt_gaussianPDFReal 0 1 y
  have hΦ (y : ℝ) : HasDerivAt Φ (φ y) y := hasDerivAt_cdf_gaussianReal 0 one_ne_zero y
  have hC : 0 ≤ C := gaussianPDFReal_nonneg 0 1 0
  have hG (y : ℝ) : HasDerivAt G (8*C*φ y-1) y := by
    have h : HasDerivAt G (4*C*(2*φ y)-1) y :=
      ((((hΦ y).const_mul 2).sub_const 1).const_mul (4*C)).sub (hasDerivAt_id y)
    convert h using 1
    ring
  have hGp (y : ℝ) : HasDerivAt (fun z => 8*C*φ z-1) (8*C*(-y*φ y)) y :=
    ((hφ y).const_mul (8*C)).sub_const 1
  have hconc : ConcaveOn ℝ (Ici 0) G := by
    apply concaveOn_of_hasDerivWithinAt2_nonpos (convex_Ici 0)
      (fun y _ => (hG y).continuousAt.continuousWithinAt)
      (fun y _ => (hG y).hasDerivWithinAt) (fun y _ => (hGp y).hasDerivWithinAt)
    intro y hy
    have hy0 : 0 ≤ y := interior_subset hy
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hy0) (gaussianPDFReal_nonneg 0 1 y))
  have hG0 : G 0 = 0 := by
    dsimp [G,Φ]
    rw [cdf_gaussianReal_zero_zero one_ne_zero]
    ring
  have hH0 : H 0 = 0 := by
    dsimp [H,C,Φ]
    rw [cdf_gaussianReal_zero_zero one_ne_zero]
    ring
  have hH (y : ℝ) : HasDerivAt H (φ y*G y) y := by
    have h : HasDerivAt H (-y*φ y -
        ((4*C*φ y)*(1-Φ y)+(4*C*Φ y)*(-φ y))) y :=
      (hφ y).sub (((hΦ y).const_mul (4*C)).mul ((hΦ y).const_sub 1))
    convert h using 1
    dsimp [G]
    ring
  have hlim : Tendsto H atTop (𝓝 0) := by
    have h := tendsto_gaussianPDFReal_standard_atTop.sub
      (((tendsto_cdf_atTop (gaussianReal 0 1)).const_mul (4*C)).mul
        ((tendsto_cdf_atTop (gaussianReal 0 1)).const_sub 1))
    simpa only [H,φ,Φ,mul_one,sub_self,mul_zero,sub_zero] using h
  have h := nonneg_of_concave_derivative_factor hconc hG0 hH0 (fun y _ => hH y)
    (fun y _ => gaussianPDFReal_nonneg 0 1 y) hlim hx
  exact sub_nonneg.mp h

/-- Sharp comparison in actual standard Gaussian CDF coordinates. -/
theorem gaussian_cdf_product_le_density (x : ℝ) :
    4 * gaussianPDFReal 0 1 0 * cdf (gaussianReal 0 1) x *
      (1-cdf (gaussianReal 0 1) x) ≤ gaussianPDFReal 0 1 x := by
  by_cases hx : 0 ≤ x
  · exact gaussian_cdf_product_le_density_nonneg hx
  · have h := gaussian_cdf_product_le_density_nonneg (neg_nonneg.mpr (le_of_not_ge hx))
    rw [gaussianPDFReal_zero_neg,cdf_gaussianReal_zero_neg one_ne_zero] at h
    convert h using 1
    ring

/-- The sharp Gaussian profile versus Bernoulli variance comparison, including both endpoints. -/
theorem standardGaussianProfile_product_le {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    4 * standardGaussianProfile (1/2) * a * (1-a) ≤ standardGaussianProfile a := by
  by_cases h0 : a = 0
  · simp [h0]
  by_cases h1 : a = 1
  · simp [h1]
  have hai : a ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne ha.1 (Ne.symm h0),lt_of_le_of_ne ha.2 h1⟩
  have h := gaussian_cdf_product_le_density (gaussianQuantile 0 1 a)
  rw [cdf_gaussianQuantile 0 one_ne_zero hai] at h
  rw [standardGaussianProfile_half,standardGaussianProfile,ite_eq_left hai]
  simpa only [gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero,zero_pow (by decide : 2 ≠ 0),
    neg_zero,zero_div,Real.exp_zero,mul_one] using h

/-- The sharp coefficient in the standard normalization. -/
theorem four_mul_standardGaussianProfile_half :
    4 * standardGaussianProfile (1/2) = Real.sqrt (8/Real.pi) := by
  rw [standardGaussianProfile_half]
  have hsq : (4*(Real.sqrt (2*Real.pi))⁻¹)^2 = 8/Real.pi := by
    rw [mul_pow,inv_pow,Real.sq_sqrt (by positivity)]
    field_simp
    ring
  have h8 : 0 ≤ (8 : ℝ)/Real.pi := by positivity
  have hn : 0 ≤ 4*(Real.sqrt (2*Real.pi))⁻¹ := by positivity
  nlinarith [Real.sq_sqrt h8,Real.sqrt_nonneg (8/Real.pi)]

/-- Sharp comparison with the explicit coefficient, including zero and one. -/
theorem sqrt_eight_div_pi_mul_le_standardGaussianProfile {a : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) :
    Real.sqrt (8/Real.pi) * a * (1-a) ≤ standardGaussianProfile a := by
  rw [← four_mul_standardGaussianProfile_half]
  exact standardGaussianProfile_product_le ha

end ProbabilityTheory
