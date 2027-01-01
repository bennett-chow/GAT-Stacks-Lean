/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Probability.Gaussian.TailMoments
import RicciFlow.MeasureTheory.Integral.Threshold

/-!
# Localized moments from Gaussian set comparison

Convex order is applied under the original probability measure, whose scalar
variable is centered. The restricting set is arbitrary; its conditional law is
never assumed to be centered. For nonmeasurable sets, mass means outer mass
and the integral uses Mathlib's measure restriction. The rough estimate
includes zero-mass sets.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ENNReal NNReal

namespace ProbabilityTheory

private theorem convexOn_abs_rpow_threshold {p : ℝ} (hp : 1 ≤ p) (c : ℝ) :
    ConvexOn ℝ univ (fun x : ℝ => max (|x| ^ p - c) 0) := by
  have him : (fun x : ℝ => ‖x‖) '' univ = Ici 0 := by
    ext y
    constructor
    · rintro ⟨x, _, rfl⟩
      exact norm_nonneg x
    · intro hy
      exact ⟨y, mem_univ _, Real.norm_of_nonneg hy⟩
  have hc : ConvexOn ℝ univ (fun x : ℝ => |x| ^ p) := by
    simpa only [Function.comp_def, Real.norm_eq_abs] using
      (show ConvexOn ℝ ((fun x : ℝ => ‖x‖) '' univ) (fun r : ℝ => r ^ p) from
        him ▸ convexOn_rpow hp).comp (convexOn_norm convex_univ)
        (him ▸ Real.monotoneOn_rpow_Ici_of_exponent_nonneg (by linarith))
  convert! (hc.add_const (-c)).sup (convexOn_const (0 : ℝ) convex_univ) using 1

/-- Localized moments from the original probability law's Gaussian set bound.
The positive-mass hypothesis keeps the inverse CDF strictly inside its domain. -/
theorem localized_abs_rpow_le_gaussian_tail_of_set_bound
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {q : Ω → ℝ} (hm : Measurable q) (hq : Integrable q μ)
    (hmean : (∫ x, q x ∂μ) = 0) {σ : ℝ} (hσ : 0 < σ)
    (hset : ∀ S : Set Ω, MeasurableSet S →
      (∫ x in S, q x ∂μ) ≤ σ * standardGaussianProfile (μ.real S))
    {p : ℝ} (hp : 1 ≤ p) (A : Set Ω) (ha : 0 < μ.real A) :
    (∫ x in A, |q x| ^ p ∂μ) ≤ 2 * σ ^ p *
      ∫ r in Ioi (gaussianQuantile 0 1 (1 - μ.real A / 2)),
        r ^ p * gaussianPDFReal 0 1 r := by
  let b := gaussianQuantile 0 1 (1-μ.real A/2)
  have ha1 : μ.real A ≤ 1 := measureReal_le_one
  have hap : 1-μ.real A/2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hb0 : 0 ≤ b := by
    apply (strictMono_cdf_gaussianReal 0 (by norm_num : (1 : ℝ≥0) ≠ 0)).le_iff_le.mp
    rw [cdf_gaussianReal_zero_zero (by norm_num : (1 : ℝ≥0) ≠ 0),
      cdf_gaussianQuantile 0 (by norm_num : (1 : ℝ≥0) ≠ 0) hap]
    linarith
  have hqp := (integrable_and_integral_abs_rpow_le_of_gaussian_set_bound
    hm hq hmean hσ hset hp).1
  have hp0 : 0 ≤ p := by linarith
  have hgp : Integrable (fun y : ℝ => |y| ^ p)
      (gaussianReal 0 (NNReal.mk (σ^2) (sq_nonneg σ))) := by
    simpa only [ENNReal.coe_toReal, NNReal.coe_mk, id_eq, Real.norm_eq_abs] using
      (memLp_id_gaussianReal (μ := 0) (v := NNReal.mk (σ^2) (sq_nonneg σ))
        (NNReal.mk p hp0)).integrable_norm_rpow'
  have hc := integrable_and_integral_gaussian_convex_order_of_set_bound
    hm hq hmean hσ hset (convexOn_abs_rpow_threshold hp ((σ*b)^p))
      (integrable_hinge hgp ((σ*b)^p))
  calc
    _ ≤ (σ*b)^p * μ.real A +
        ∫ y : ℝ, max (|y| ^ p - (σ*b)^p) 0
          ∂gaussianReal 0 (NNReal.mk (σ^2) (sq_nonneg σ)) :=
      (setIntegral_le_threshold_add_hinge hqp A ((σ*b)^p)).trans (add_le_add le_rfl hc.2)
    _ = _ := by
      rw [integral_abs_rpow_hinge_gaussian_scale (by linarith : 0 < p) hb0 hσ,
        Real.mul_rpow hσ.le hb0]
      dsimp only [b]
      rw [cdf_gaussianQuantile 0 (by norm_num : (1 : ℝ≥0) ≠ 0) hap]
      ring

/-- A uniform localized mass-logarithm bound, including sets of zero mass.
The zero-mass branch is proved using the zero restricted measure; no endpoint quantile is used. -/
theorem localized_abs_rpow_le_mass_log_of_set_bound
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {q : Ω → ℝ} (hm : Measurable q) (hq : Integrable q μ)
    (hmean : (∫ x, q x ∂μ) = 0) {σ : ℝ} (hσ : 0 < σ)
    (hset : ∀ S : Set Ω, MeasurableSet S →
      (∫ x in S, q x ∂μ) ≤ σ * standardGaussianProfile (μ.real S))
    {p : ℝ} (hp : 1 ≤ p) (A : Set Ω) :
    (∫ x in A, |q x| ^ p ∂μ) ≤
      σ^p * gaussianLocalizedMomentConstant p *
        μ.real A * (Real.log (2/μ.real A))^(p/2) := by
  by_cases ha : μ.real A = 0
  · have hz : μ A = 0 := (measureReal_eq_zero_iff (by finiteness)).mp ha
    have hr : μ.restrict A = 0 := Measure.restrict_eq_zero.mpr hz
    simp [hr,ha]
  · have ha0 : 0 < μ.real A := lt_of_le_of_ne measureReal_nonneg (Ne.symm ha)
    have hs := localized_abs_rpow_le_gaussian_tail_of_set_bound hm hq hmean hσ hset hp A ha0
    have ht := gaussian_quantile_tail_moment_le_mass_log hp ha0 (measureReal_le_one (μ := μ))
    calc
      _ ≤ 2 * σ^p * ∫ r in Ioi (gaussianQuantile 0 1 (1-μ.real A/2)),
          r^p * gaussianPDFReal 0 1 r := hs
      _ = σ^p * (2 * ∫ r in Ioi (gaussianQuantile 0 1 (1-μ.real A/2)),
          r^p * gaussianPDFReal 0 1 r) := by ring
      _ ≤ σ^p * (gaussianLocalizedMomentConstant p * μ.real A *
          (Real.log (2/μ.real A))^(p/2)) :=
        mul_le_mul_of_nonneg_left ht (Real.rpow_nonneg hσ.le _)
      _ = _ := by ring

end ProbabilityTheory
