/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Probability.Gaussian.Quantile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sharp centered Gaussian interval bounds

For every positive variance, the centered interval maximizes Gaussian mass
among intervals of the same length. The exact profile has the density at zero
as its optimal first-order coefficient.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-- A centered Gaussian density decreases with squared distance, also at zero variance. -/
theorem gaussianPDFReal_zero_le_of_sq_le (v : ℝ≥0) {x y : ℝ} (h : y ^ 2 ≤ x ^ 2) :
    gaussianPDFReal 0 v x ≤ gaussianPDFReal 0 v y := by
  unfold gaussianPDFReal
  simp only [sub_zero]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Real.sqrt_nonneg _))
  apply Real.exp_le_exp.mpr
  exact div_le_div_of_nonneg_right (neg_le_neg h) (by positivity)

/-- A centered interval maximizes Gaussian mass among intervals of its length. -/
theorem cdf_gaussianReal_increment_le_centered {v : ℝ≥0} (hv : v ≠ 0)
    (x : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    cdf (gaussianReal 0 v) (x+h) - cdf (gaussianReal 0 v) x ≤
      2*cdf (gaussianReal 0 v) (h/2)-1 := by
  let F := fun z : ℝ => cdf (gaussianReal 0 v) (z+h) - cdf (gaussianReal 0 v) z
  have hd (z : ℝ) : HasDerivAt F
      (gaussianPDFReal 0 v (z+h)-gaussianPDFReal 0 v z) z := by
    convert (show HasDerivAt _ _ z from
      ((hasDerivAt_cdf_gaussianReal 0 hv (z+h)).comp z
        ((hasDerivAt_id z).add_const h)).sub (hasDerivAt_cdf_gaussianReal 0 hv z)) using 1
    · ext w
      rfl
    · ring
  have hc : Continuous F := continuous_iff_continuousAt.mpr (fun z => (hd z).continuousAt)
  have hm : MonotoneOn F (Iic (-h/2)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Iic _) hc.continuousOn
      (fun z _ => (hd z).differentiableAt.differentiableWithinAt)
    intro z hz
    rw [(hd z).deriv]
    apply sub_nonneg.mpr
    apply gaussianPDFReal_zero_le_of_sq_le
    have hz' : z ∈ Iic (-h/2) := interior_subset hz
    change z ≤ -h/2 at hz'
    nlinarith
  have ha : AntitoneOn F (Ici (-h/2)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _) hc.continuousOn
      (fun z _ => (hd z).differentiableAt.differentiableWithinAt)
    intro z hz
    rw [(hd z).deriv]
    apply sub_nonpos.mpr
    apply gaussianPDFReal_zero_le_of_sq_le
    have hz' : z ∈ Ici (-h/2) := interior_subset hz
    change -h/2 ≤ z at hz'
    nlinarith
  have hb : F x ≤ F (-h/2) := by
    rcases le_total x (-h/2) with hx | hx
    · exact hm hx (by simp) hx
    · exact ha (by simp) hx hx
  have he : F (-h/2) = 2*cdf (gaussianReal 0 v) (h/2)-1 := by
    dsimp [F]
    rw [show -h/2+h=h/2 by ring, show -h/2= -(h/2) by ring,
      cdf_gaussianReal_zero_neg hv]
    ring
  exact hb.trans_eq he

/-- A Gaussian CDF increment is bounded by its length times the maximal density. -/
theorem cdf_gaussianReal_sub_le_density_zero_mul {v : ℝ≥0} (hv : v ≠ 0)
    {x y : ℝ} (hxy : x ≤ y) :
    cdf (gaussianReal 0 v) y-cdf (gaussianReal 0 v) x ≤
      gaussianPDFReal 0 v 0*(y-x) := by
  apply convex_univ.image_sub_le_mul_sub_of_deriv_le
    (continuous_cdf_gaussianReal 0 hv).continuousOn
    (fun z _ => (hasDerivAt_cdf_gaussianReal 0 hv z).differentiableAt.differentiableWithinAt)
    _ x (mem_univ _) y (mem_univ _) hxy
  intro z _
  rw [(hasDerivAt_cdf_gaussianReal 0 hv z).deriv]
  exact gaussianPDFReal_zero_le_of_sq_le v (by nlinarith [sq_nonneg z])

/-- The centered Gaussian interval profile has the density-at-zero linear bound. -/
theorem cdf_gaussianReal_centered_le_linear {v : ℝ≥0} (hv : v ≠ 0)
    {h : ℝ} (hh : 0 ≤ h) :
    2*cdf (gaussianReal 0 v) (h/2)-1 ≤ gaussianPDFReal 0 v 0*h := by
  have hb := cdf_gaussianReal_sub_le_density_zero_mul hv (x := 0) (y := h/2)
    (by positivity)
  rw [cdf_gaussianReal_zero_zero hv] at hb
  nlinarith

/-- Derivative of the smooth signed-shift profile; this is not the absolute-shift TV function. -/
theorem hasDerivAt_gaussian_centered_profile_zero (c : ℝ) :
    HasDerivAt (fun d : ℝ => 2*cdf (gaussianReal 0 1) (d/(2*c))-1)
      (1/(Real.sqrt (2*Real.pi)*c)) 0 := by
  have hd := (((hasDerivAt_cdf_gaussianReal 0 one_ne_zero (0/(2*c))).comp 0
    ((hasDerivAt_id (0 : ℝ)).div_const (2*c))).const_mul 2).sub_const 1
  convert hd using 1
  · ext d
    rfl
  · simp only [zero_div, gaussianPDFReal, NNReal.coe_one, sub_zero, mul_one,
      zero_pow (by decide : (2 : ℕ)≠0), neg_zero, Real.exp_zero]
    field_simp

/-- An inverse-Gaussian displacement bound implies the exact Gaussian oscillation profile. -/
theorem abs_sub_le_gaussian_profile_of_quantile_bound
    {a b h : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1)
    (hh : 0 ≤ h) (hQ : |gaussianQuantile 0 1 a - gaussianQuantile 0 1 b| ≤ h) :
    |a-b| ≤ 2*cdf (gaussianReal 0 1) (h/2)-1 := by
  have oneSide {a b : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1)
      (hq : gaussianQuantile 0 1 b ≤ gaussianQuantile 0 1 a+h) :
      b-a ≤ 2*cdf (gaussianReal 0 1) (h/2)-1 := by
    have hm := (strictMono_cdf_gaussianReal 0 one_ne_zero).monotone hq
    rw [cdf_gaussianQuantile 0 one_ne_zero hb] at hm
    have hi := cdf_gaussianReal_increment_le_centered one_ne_zero
      (gaussianQuantile 0 1 a) hh
    rw [cdf_gaussianQuantile 0 one_ne_zero ha] at hi
    linarith
  apply abs_le.mpr
  constructor
  · have h := oneSide ha hb (by have h := (abs_le.mp hQ).1; linarith)
    linarith
  · exact oneSide hb ha (by have h := (abs_le.mp hQ).2; linarith)

/-- The exact heat-scale Gaussian profile is bounded by the sharp linear coefficient. -/
theorem gaussian_profile_heat_le_linear {τ d : ℝ} (hτ : 0 < τ) (hd : 0 ≤ d) :
    2*cdf (gaussianReal 0 1) (d/(2*Real.sqrt (2*τ)))-1 ≤ d/(2*Real.sqrt (Real.pi*τ)) := by
  have hs : 0 < Real.sqrt (2*τ) := Real.sqrt_pos.mpr (by positivity)
  have h := cdf_gaussianReal_centered_le_linear one_ne_zero
    (show 0 ≤ d/Real.sqrt (2*τ) from div_nonneg hd hs.le)
  have he : gaussianPDFReal 0 1 0 * (d/Real.sqrt (2*τ)) =
      d/(2*Real.sqrt (Real.pi*τ)) := by
    simp only [gaussianPDFReal, NNReal.coe_one, sub_zero, mul_one,
      zero_pow (by decide : (2 : ℕ)≠0), neg_zero, zero_div, Real.exp_zero]
    have hsqrt : Real.sqrt (2*Real.pi)*Real.sqrt (2*τ) =
        2*Real.sqrt (Real.pi*τ) := by
      rw [← Real.sqrt_mul (by positivity)]
      calc
        _ = Real.sqrt (4*(Real.pi*τ)) := by congr 1; ring
        _ = _ := by
          rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
            rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    calc
      _ = d/(Real.sqrt (2*Real.pi)*Real.sqrt (2*τ)) := by ring
      _ = _ := by rw [hsqrt]
  rw [he] at h
  convert h using 2
  congr 2
  ring
end ProbabilityTheory
