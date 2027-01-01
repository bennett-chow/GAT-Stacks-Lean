/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Curvature.ConformalCircle
import DifferentialGeometry.Geometry.Connection.TensorNabla.Differentiability.Tensor
import Mathlib.MeasureTheory.Integral.CircleIntegral

/-! # Smooth defining functions and the sign of boundary curvature

Positivity of the actual pointwise covariant Hessian of a smooth defining
function forces nonnegative signed geodesic curvature. The defining function
is constant on the unit circle and has positive outward radial derivative;
its normal-gradient formula is derived from these geometric level-set data.
-/
noncomputable section
open Set InnerProductSpace Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection
namespace RicciFlow.VolumeDichotomy

private theorem tangent_fderiv_eq_zero_of_constant_circle
    {A : ℂ → ℝ} {c : ℝ} (hA : Differentiable ℝ A)
    (hconstant : ∀ w : ℂ, ‖w‖ = 1 → A w = c)
    {z : ℂ} (hz : ‖z‖ = 1) : fderiv ℝ A z (Complex.I * z) = 0 := by
  let γ : ℝ → ℂ := fun t => circleMap 0 1 t * z
  have hγ : HasDerivAt γ (Complex.I * z) 0 := by
    simpa [γ, circleMap] using (hasDerivAt_circleMap 0 1 0).mul_const z
  have hγzero : γ 0 = z := by simp [γ, circleMap]
  have hc : (fun t => A (γ t)) = fun _ => c := by
    funext t
    apply hconstant
    simp [γ, hz, circleMap]
  have hd := (hA (γ 0)).hasFDerivAt.comp_hasDerivAt 0 hγ
  have hd' : HasDerivAt (fun t => A (γ t)) (fderiv ℝ A z (Complex.I * z)) 0 := by
    simpa only [hγzero, Function.comp_def] using! hd
  rw [hc] at hd'
  exact hd'.unique (hasDerivAt_const 0 c)

/-- A smooth defining function constant on the unit circle, with outward
gradient and nonnegative covariant Hessian, gives nonnegative signed
geodesic curvature for the counterclockwise conformal circle. -/
private theorem circle_sign_of_defining_function
    {f ρ : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (hρ : ContDiff ℝ ∞ ρ)
    {c : ℝ} (hlevel : ∀ w : ℂ, ‖w‖ = 1 → ρ w = c)
    {z : ℂ} (hz : ‖z‖ = 1) {a : ℝ} (ha : 0 < a)
    (hnormal : gradient ρ z = a • z)
    (hhessian : ∀ Y : ℂ → ℂ, ContDiff ℝ ∞ Y →
      0 ≤ fderiv ℝ (fun w => fderiv ℝ ρ w (Y w)) z (Y z) -
        fderiv ℝ ρ z
          (LeviCivita (conformalEuclideanMetric f hf) Y z (Y z))) :
    0 ≤ conformalCircleGeodesicCurvature f hf z := by
  let T := conformalCircleTangent f
  have hT : ContDiff ℝ ∞ T :=
    hf.neg.exp.smul (contDiff_const.mul contDiff_id)
  have hρdiff : Differentiable ℝ ρ := hρ.differentiable (by simp)
  have hA : Differentiable ℝ (fun w => fderiv ℝ ρ w (T w)) := by
    exact ((hρ.fderiv_right (by simp)).clm_apply hT).differentiable (by simp)
  have hAzero : ∀ w : ℂ, ‖w‖ = 1 → fderiv ℝ ρ w (T w) = 0 := by
    intro w hw
    change fderiv ℝ ρ w (Real.exp (-f w) • (Complex.I * w)) = 0
    rw [map_smul, tangent_fderiv_eq_zero_of_constant_circle hρdiff hlevel hw]
    simp
  have hAtangent := tangent_fderiv_eq_zero_of_constant_circle hA hAzero hz
  have hAderiv : fderiv ℝ (fun w => fderiv ℝ ρ w (T w)) z (T z) = 0 := by
    change fderiv ℝ (fun w => fderiv ℝ ρ w (T w)) z
      (Real.exp (-f z) • (Complex.I * z)) = 0
    rw [map_smul, hAtangent]
    simp
  have hH := hhessian T hT
  rw [hAderiv] at hH
  let V : ℂ := LeviCivita (conformalEuclideanMetric f hf) T z (T z)
  have hnormal' : fderiv ℝ ρ z V = a * inner ℝ z V := by
    rw [← inner_gradient_left, hnormal, real_inner_smul_left]
  change 0 ≤ 0 - fderiv ℝ ρ z V at hH
  rw [hnormal'] at hH
  have hinner : inner ℝ V z ≤ 0 := by
    rw [real_inner_comm]
    exact nonpos_of_mul_nonpos_right (by linarith : a * inner ℝ z V ≤ 0) ha
  change 0 ≤ (conformalEuclideanMetric f hf).inner z V (conformalCircleNormal f z)
  rw [conformalEuclideanMetric_inner]
  unfold conformalCircleNormal
  rw [real_inner_smul_right]
  exact mul_nonneg (Real.exp_pos _).le
    (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (Real.exp_pos _).le) hinner)

private theorem gradient_radial_of_constant_circle
    {ρ : ℂ → ℝ} (hρ : ContDiff ℝ ∞ ρ) {c : ℝ}
    (hlevel : ∀ w : ℂ, ‖w‖ = 1 → ρ w = c)
    {z : ℂ} (hz : ‖z‖ = 1) :
    gradient ρ z = fderiv ℝ ρ z z • z := by
  have ht := tangent_fderiv_eq_zero_of_constant_circle
    (hρ.differentiable (by simp)) hlevel hz
  have hg : inner ℝ (gradient ρ z) z = fderiv ℝ ρ z z := inner_gradient_left
  have hgt : inner ℝ (gradient ρ z) (Complex.I * z) = 0 := by
    rw [inner_gradient_left, ht]
  have hn : z.re ^ 2 + z.im ^ 2 = 1 := by
    have h := Complex.normSq_eq_norm_sq z
    rw [hz] at h
    simpa [Complex.normSq_apply, pow_two] using h
  simp only [Complex.inner, Complex.mul_re, Complex.mul_im, Complex.conj_re,
    Complex.conj_im, Complex.I_re, Complex.I_im, zero_mul, one_mul,
    zero_sub] at hg hgt
  apply Complex.ext
  · simp only [Complex.smul_re, smul_eq_mul]
    linear_combination z.re * hg - z.im * hgt - (gradient ρ z).re * hn
  · simp only [Complex.smul_im, smul_eq_mul]
    linear_combination z.im * hg + z.re * hgt - (gradient ρ z).im * hn

/-- Pointwise positivity of the actual covariant Hessian of an outward
defining function forces nonnegative signed boundary curvature. -/
theorem conformalCircleGeodesicCurvature_nonneg_of_convex_defining_function
    {f ρ : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (hρ : ContDiff ℝ ∞ ρ)
    {c : ℝ} (hlevel : ∀ w : ℂ, ‖w‖ = 1 → ρ w = c)
    {z : ℂ} (hz : ‖z‖ = 1) (houtward : 0 < fderiv ℝ ρ z z)
    (hhessian : ∀ v : TangentSpace 𝓘(ℝ, ℂ) z,
      0 ≤ abstractHessian (conformalEuclideanMetric f hf) ρ z v v) :
    0 ≤ conformalCircleGeodesicCurvature f hf z := by
  refine circle_sign_of_defining_function hf hρ hlevel hz houtward
    (gradient_radial_of_constant_circle hρ hlevel hz) ?_
  intro Y hY
  have hθ : MDiffAtCotangent (mvfderiv (I := 𝓘(ℝ, ℂ)) ρ) z :=
    ((cotangentCov_mvfderiv_smooth hρ.contMDiff) z).mdifferentiableAt (by simp)
  have hYmd : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ))
      (fun w => (⟨w, Y w⟩ : TangentBundle 𝓘(ℝ, ℂ) ℂ)) z := by
    rw [mdifferentiableAt_totalSpace]
    refine ⟨mdifferentiableAt_id, ?_⟩
    convert! (hY.differentiable (by simp) z).mdifferentiableAt with w
    simp
  have hp := cotangentCov_dualPairing (LeviCivita (conformalEuclideanMetric f hf))
    hθ hYmd (Y z)
  have hp' : fderiv ℝ (fun w => fderiv ℝ ρ w (Y w)) z (Y z) =
      abstractHessian (conformalEuclideanMetric f hf) ρ z (Y z) (Y z) +
        fderiv ℝ ρ z (LeviCivita (conformalEuclideanMetric f hf) Y z (Y z)) := by
    simpa only [mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply,
      NormedSpace.fromTangentSpace, ContinuousLinearEquiv.refl_apply] using! hp
  rw [hp']
  linarith [hhessian (Y z)]

end RicciFlow.VolumeDichotomy
