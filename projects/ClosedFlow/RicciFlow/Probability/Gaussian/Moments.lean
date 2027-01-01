/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Probability.Gaussian.ConvexOrder
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# Sharp scalar moments from Gaussian measurable-set bounds

Real-power Gaussian integrals and exponential moments, applied through convex order.
The comparison theorem establishes integrability before comparing ordinary integrals.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal NNReal

namespace ProbabilityTheory

private theorem integral_abs_rpow_mul_exp_neg_mul_sq {p b : ℝ} (hp : -1 < p) (hb : 0 < b) :
    (∫ x : ℝ, |x| ^ p * Real.exp (-b * x^2)) =
      b ^ (-(p+1)/2) * Real.Gamma ((p+1)/2) := by
  have he : (fun x : ℝ => |x|^p * Real.exp (-b*x^2)) =
      (fun x : ℝ => |x|^p * Real.exp (-b*|x|^2)) := by
    funext x
    rw [sq_abs]
  rw [he, integral_comp_abs (f := fun x : ℝ => x^p * Real.exp (-b*x^2))]
  have hg := integral_rpow_mul_exp_neg_mul_rpow
    (p := (2:ℝ)) (q := p) (b := b) (by norm_num) hp hb
  simp only [Real.rpow_two] at hg
  rw [hg]
  ring
private theorem integrable_abs_rpow_gaussian {m : ℝ} {v : ℝ≥0} {p : ℝ} (hp : 0 ≤ p) :
    Integrable (fun x : ℝ => |x|^p) (gaussianReal m v) := by
  simpa only [ENNReal.coe_toReal,NNReal.coe_mk,id_eq,Real.norm_eq_abs] using
    (memLp_id_gaussianReal (μ := m) (v := v) (NNReal.mk p hp)).integrable_norm_rpow'

/-- The exact absolute real-power moment of the standard normal law, including exponents
strictly above the integrability threshold -1. -/
theorem integral_abs_rpow_standardGaussian {p : ℝ} (hp : -1 < p) :
    (∫ x : ℝ, |x|^p ∂gaussianReal 0 1) =
      (2 : ℝ)^(p/2) * Real.Gamma ((p+1)/2) / Real.sqrt Real.pi := by
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1 : ℝ≥0) ≠ 0)]
  have he : (fun x : ℝ => gaussianPDFReal 0 1 x • |x|^p) =
      (fun x : ℝ => (Real.sqrt (2*Real.pi))⁻¹ * (|x|^p * Real.exp (-(1/2 : ℝ)*x^2))) := by
    funext x
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, smul_eq_mul]
    rw [show -x^2 / 2 = -(1/2 : ℝ)*x^2 by ring]
    ring
  rw [he, integral_const_mul, integral_abs_rpow_mul_exp_neg_mul_sq hp (by norm_num)]
  have hr : (1/2 : ℝ)^(-(p+1)/2) = (2 : ℝ)^((p+1)/2) := by
    rw [show (1/2 : ℝ) = (2:ℝ)⁻¹ by norm_num,
      Real.inv_rpow (by norm_num : (0:ℝ) ≤ 2),
      show -(p+1)/2 = -((p+1)/2) by ring,
      Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), inv_inv]
  rw [hr, show (p+1)/2 = p/2 + (1/2 : ℝ) by ring,
    Real.rpow_add (by norm_num : (0:ℝ) < 2), ← Real.sqrt_eq_rpow,
    Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  field_simp

/-- The exact absolute moment of a centered Gaussian with positive standard deviation. -/
theorem integral_abs_rpow_gaussianReal_scale {p σ : ℝ} (hp : -1 < p) (hσ : 0 < σ) :
    (∫ x : ℝ, |x|^p ∂gaussianReal 0 (NNReal.mk (σ^2) (sq_nonneg σ))) =
      σ^p * ((2:ℝ)^(p/2) * Real.Gamma ((p+1)/2) / Real.sqrt Real.pi) := by
  have hm : (gaussianReal 0 1).map (fun x : ℝ => σ*x) =
      gaussianReal 0 (NNReal.mk (σ^2) (sq_nonneg σ)) := by
    simpa only [mul_zero, mul_one] using gaussianReal_map_const_mul (μ := 0) (v := 1) σ
  have hmeas : Measurable (fun x : ℝ => |x|^p) :=
    continuous_abs.measurable.pow_const p
  rw [← hm, integral_map (by fun_prop) hmeas.aestronglyMeasurable]
  simp_rw [abs_mul, abs_of_pos hσ, Real.mul_rpow hσ.le (abs_nonneg _)]
  rw [integral_const_mul, integral_abs_rpow_standardGaussian hp]

private theorem convexOn_abs_rpow {p : ℝ} (hp : 1 ≤ p) :
    ConvexOn ℝ univ (fun x : ℝ => |x|^p) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  change |a*x+b*y|^p ≤ a*|x|^p+b*|y|^p
  calc
    _ ≤ (a*|x|+b*|y|)^p := Real.rpow_le_rpow (abs_nonneg _) (by
      simpa only [smul_eq_mul, Real.norm_eq_abs] using
        (convexOn_norm (convex_univ : Convex ℝ (univ : Set ℝ))).2
          (mem_univ x) (mem_univ y) ha hb hab) (by linarith)
    _ ≤ _ := (convexOn_rpow hp).2 (abs_nonneg x) (abs_nonneg y) ha hb hab

/-- Every centered random variable satisfying the Gaussian measurable-set bound has the
sharp Gaussian absolute moment bound for every real exponent at least one. -/
theorem integrable_and_integral_abs_rpow_le_of_gaussian_set_bound
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {q : Ω → ℝ} (hm : Measurable q) (hq : Integrable q μ)
    (hmean : (∫ x, q x ∂μ) = 0) {σ : ℝ} (hσ : 0 < σ)
    (hset : ∀ A : Set Ω, MeasurableSet A →
      (∫ x in A, q x ∂μ) ≤ σ * standardGaussianProfile (μ.real A))
    {p : ℝ} (hp : 1 ≤ p) :
    Integrable (fun x => |q x|^p) μ ∧
      (∫ x, |q x|^p ∂μ) ≤
        σ^p * ((2:ℝ)^(p/2) * Real.Gamma ((p+1)/2) / Real.sqrt Real.pi) := by
  have h := integrable_and_integral_gaussian_convex_order_of_set_bound
    hm hq hmean hσ hset (convexOn_abs_rpow hp)
    (integrable_abs_rpow_gaussian (by linarith : 0 ≤ p))
  rw [integral_abs_rpow_gaussianReal_scale (by linarith : -1 < p) hσ] at h
  exact h

/-- Gaussian measurable-set domination implies all exponential moment bounds, for both
signs of the real parameter; integrability is part of the conclusion. -/
theorem integrable_and_integral_exp_le_of_gaussian_set_bound
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {q : Ω → ℝ} (hm : Measurable q) (hq : Integrable q μ)
    (hmean : (∫ x, q x ∂μ) = 0) {σ : ℝ} (hσ : 0 < σ)
    (hset : ∀ A : Set Ω, MeasurableSet A →
      (∫ x in A, q x ∂μ) ≤ σ * standardGaussianProfile (μ.real A))
    (l : ℝ) :
    Integrable (fun x => Real.exp (l * q x)) μ ∧
      (∫ x, Real.exp (l * q x) ∂μ) ≤ Real.exp (σ^2 * l^2 / 2) := by
  have hc : ConvexOn ℝ univ (fun y : ℝ => Real.exp (l*y)) := by
    convert! convexOn_exp.comp_linearMap (LinearMap.mul ℝ ℝ l) using 1
  have h := integrable_and_integral_gaussian_convex_order_of_set_bound
    hm hq hmean hσ hset hc (integrable_exp_mul_gaussianReal l)
  have he : (∫ y : ℝ, Real.exp (l*y) ∂gaussianReal 0 (NNReal.mk (σ^2) (sq_nonneg σ))) =
      Real.exp (σ^2*l^2/2) := by
    simpa only [mgf,zero_mul,zero_add,NNReal.coe_mk] using
      congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := NNReal.mk (σ^2) (sq_nonneg σ))) l
  exact ⟨h.1,he ▸ h.2⟩

end ProbabilityTheory
