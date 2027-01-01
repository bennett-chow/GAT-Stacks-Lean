/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import DifferentialGeometry.Geometry.Curvature.ConformalPlane
import DifferentialGeometry.Geometry.Metric.RicciSoliton.SurfaceIdentities
import DifferentialGeometry.Geometry.Curvature.DimensionTwo.RicciScalar
import DifferentialGeometry.Geometry.Operator.NormGradSqScaling
import DifferentialGeometry.Geometry.Curvature.Metric.Scaling
import Mathlib.Tactic

/-! # Hamilton's cigar as a steady gradient Ricci soliton -/
noncomputable section

namespace RicciFlow.Geometry.CigarPotential

open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Analysis
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open Bundle Manifold InnerProductSpace
open scoped Manifold ContDiff RealInnerProductSpace

set_option backward.isDefEq.respectTransparency false

def denominator (z : ℂ) : ℝ := 1 + ‖z‖^2

theorem denominator_pos (z : ℂ) : 0 < denominator z := by
  unfold denominator
  positivity

private theorem dden (z : ℂ) : HasFDerivAt denominator (2 • innerSL ℝ z) z := by
  have h := ((hasStrictFDerivAt_norm_sq z).hasFDerivAt).const_add (1:ℝ)
  apply h.congr_fderiv
  ext v
  simp [two_smul]

def factor (z : ℂ) : ℝ := -(Real.log (denominator z))/2

theorem factor_smooth : ContDiff ℝ ∞ factor :=
  ((contDiff_const.add (contDiff_norm_sq ℝ)).log (fun z => (denominator_pos z).ne')).neg.div_const 2

def metric : SmoothRiemannianMetric 𝓘(ℝ, ℂ) ℂ := conformalEuclideanMetric factor factor_smooth

def potential : C^∞⟮𝓘(ℝ, ℂ), ℂ; ℝ⟯ :=
  ⟨fun z => 2*factor z, (contDiff_const.mul factor_smooth).contMDiff⟩

-- BEGIN READER cigar_inner
theorem cigar_inner (z v w : ℂ) : metric.inner z v w = inner ℝ v w / denominator z := by
  change Real.exp (2 * factor z) * inner ℝ v w = _
  rw [show 2 * factor z = -Real.log (denominator z) by unfold factor; ring,
    Real.exp_neg, Real.exp_log (denominator_pos z)]
  ring
-- END READER cigar_inner

theorem factor_directional (z v : ℂ) :
    fderiv ℝ factor z v = -inner ℝ z v / denominator z := by
  have h := ((Real.hasDerivAt_log (denominator_pos z).ne').comp_hasFDerivAt z (dden z)).const_mul
    (-(1/2):ℝ)
  have hfun : factor = (fun y => -(1/2:ℝ) * Real.log (denominator y)) := by
    ext y
    unfold factor
    ring
  rw [hfun]
  erw [h.fderiv]
  simp [div_eq_mul_inv, two_smul]
  ring

private theorem flat_gradient_factor (z : ℂ) : gradient factor z = -(denominator z)⁻¹ • z := by
  apply ext_inner_right ℝ
  intro v
  rw [inner_gradient_left, factor_directional, real_inner_smul_left]
  ring

-- BEGIN READER potential_gradient
theorem potential_gradient (z : ℂ) : gradFun metric potential z = (-2 : ℝ) • z := by
  apply metricFlatLinear_injective metric z
  ext v
  erw [metricFlatLinear_apply, metricFlatLinear_apply, inner_gradFun]
  change mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) (potential : ℂ → ℝ) z v = metric.inner z ((-2:ℝ) • z) v
  erw [mfderiv_eq_fderiv, cigar_inner, real_inner_smul_left]
  have h := (factor_smooth.differentiable (by simp) z).hasFDerivAt.const_mul (2:ℝ)
  change fderiv ℝ (fun y => 2 * factor y) z v = _
  rw [h.fderiv]
  simp only [smul_apply, smul_eq_mul, factor_directional]
  ring
-- END READER potential_gradient

-- BEGIN READER potential_speed
theorem potential_speed (z : ℂ) :
    metric.inner z (gradFun metric potential z) (gradFun metric potential z) =
      4*‖z‖^2 / denominator z := by
  rw [potential_gradient, cigar_inner, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
  ring
-- END READER potential_speed

private theorem dir_derivative (v z : ℂ) :
    fderiv ℝ (fun y => -inner ℝ y v / denominator y) z v =
      -‖v‖^2/denominator z + 2*(inner ℝ z v)^2/(denominator z)^2 := by
  have hi := (hasDerivAt_inv (denominator_pos z).ne').comp_hasFDerivAt z (dden z)
  have h := (((innerSL ℝ v).hasFDerivAt (x:=z)).neg).mul hi
  have hfun : (fun y => -inner ℝ y v / denominator y) =
      (fun y => -inner ℝ v y * (denominator y)⁻¹) := by ext y; rw [real_inner_comm, div_eq_mul_inv]
  rw [hfun]
  erw [h.fderiv]
  simp [two_smul, real_inner_comm v z]
  field_simp [(denominator_pos z).ne']
  ring

-- BEGIN READER flat_laplacian_factor
theorem flat_laplacian_factor (z : ℂ) :
    Laplacian.laplacian factor z = -2/(denominator z)^2 := by
  rw [← complexDivergence_gradient ((factor_smooth.of_le (m := 2) (by norm_num)).contDiffAt),
    complexDivergence]
  simp only [factor_directional, dir_derivative, norm_one, Complex.norm_I, one_pow]
  have h : (inner ℝ z (1:ℂ))^2 + (inner ℝ z Complex.I)^2 = ‖z‖^2 := by
    rw [Complex.sq_norm]
    simp [real_inner_eq_re_inner ℂ, RCLike.inner_apply, Complex.normSq_apply]
    ring
  field_simp [(denominator_pos z).ne']
  unfold denominator
  nlinarith
-- END READER flat_laplacian_factor

-- BEGIN READER cigar_scalar
theorem cigar_scalar (z : ℂ) : metricScalarAt metric z = 4/denominator z := by
  have hk := planeGaussianCurvature_conformal factor_smooth z
  change planeGaussianCurvature metric z = _ at hk
  rw [flat_laplacian_factor, show -2 * factor z = Real.log (denominator z) by unfold factor; ring,
    Real.exp_log (denominator_pos z)] at hk
  unfold planeGaussianCurvature at hk
  erw [metricRm04StdAt_eq_scalar_div_two_of_finrank_eq_two
    metric Complex.finrank_real_complex] at hk
  simp only [cigar_inner, real_inner_self_eq_norm_sq, norm_one, Complex.norm_I,
    one_pow] at hk
  have ho : inner ℝ (1:ℂ) Complex.I = 0 := by simp [real_inner_eq_re_inner ℂ, RCLike.inner_apply]
  have ho' : inner ℝ Complex.I (1:ℂ) = 0 := by rw [real_inner_comm, ho]
  simp only [ho, ho', zero_div, zero_mul, zero_pow (by decide : 2 ≠ 0), sub_zero] at hk
  field_simp [(denominator_pos z).ne'] at hk ⊢
  nlinarith [denominator_pos z]
-- END READER cigar_scalar

-- BEGIN READER potential_hessian
theorem potential_hessian (z v w : ℂ) :
    hessFun metric potential z v w = -2/denominator z * metric.inner z v w := by
  erw [hessFun_eq_cov_grad metric potential.contMDiff]
  simp only [potential_gradient]
  have hd := (hasFDerivAt_id (𝕜 := ℝ) z).const_smul (-2:ℝ)
  erw [leviCivita_conformalEuclidean factor_smooth hd.differentiableAt v, hd.fderiv]
  simp only [conformalEuclideanCorrection, Pi.smul_apply, id_eq, smul_apply,
    ContinuousLinearMap.id_apply, factor_directional, flat_gradient_factor, real_inner_smul_right,
    real_inner_self_eq_norm_sq, smul_smul, cigar_inner, inner_add_left, inner_sub_left,
    real_inner_smul_left]
  rw [real_inner_comm v z]
  field_simp [(denominator_pos z).ne']
  unfold denominator
  ring
-- END READER potential_hessian

-- BEGIN READER cigar_steady
theorem cigar_steady : gradientRicciSoliton metric potential 0 := by
  intro z v w
  erw [ricciTensor_eq_half_metricScalarAt_mul_inner_of_finrank_eq_two
    metric Complex.finrank_real_complex,
    cigar_scalar, potential_hessian]
  ring
-- END READER cigar_steady

-- BEGIN READER cigar_constant
theorem cigar_constant (z : ℂ) :
    metricScalarAt metric z +
      metric.inner z (gradFun metric potential z) (gradFun metric potential z) = 4 := by
  rw [cigar_scalar, potential_speed]
  field_simp [(denominator_pos z).ne']
  unfold denominator
  ring
-- END READER cigar_constant


-- BEGIN READER cigar_drift
theorem cigar_drift (z : ℂ) :
    weightedLaplacian metric potential
      ⟨(fun q : ℂ => metricScalarAt metric q), metricScalar_smooth metric⟩ z =
        -(metricScalarAt metric z)^2 := by
  have H := gradientRicciSoliton_weightedLaplacian_scalar cigar_steady z
  rw [zero_mul, zero_sub] at H
  rw [H, Tensor0SBundle.normSq0S_eq_inner]
  have hnorm : Tensor0SBundle.inner0S metric z 2 (metricRicciAt metric z)
      (metricRicciAt metric z) = metricScalarAt metric z / 2 * metricScalarAt metric z := by
    calc
      _ = Tensor0SBundle.inner0S metric z 2
          ((metricScalarAt metric z/2) • metricTensor0S metric z) (metricRicciAt metric z) := by
        rw [← metricRicciAt_eq_half_metricScalarAt_smul_metric_of_finrank_eq_two
          metric Complex.finrank_real_complex]
      _ = _ := by rw [Tensor0SBundle.inner0S_smul_left]; rfl
  rw [hnorm]
  ring
-- END READER cigar_drift

-- BEGIN READER scalar_along_gradient
theorem scalar_along_gradient (z : ℂ) :
    mvfderiv (I := 𝓘(ℝ, ℂ)) (metricScalarAt metric) z (gradFun metric potential z) =
      16*‖z‖^2/(denominator z)^2 := by
  have h := gradientRicciSoliton_differential_scalar cigar_steady z (gradFun metric potential z)
  erw [h, ricciTensor_eq_half_metricScalarAt_mul_inner_of_finrank_eq_two
    metric Complex.finrank_real_complex, cigar_scalar, potential_speed]
  ring
-- END READER scalar_along_gradient

-- BEGIN READER cigar_laplacian
theorem cigar_laplacian (z : ℂ) :
    ΔG (I := 𝓘(ℝ, ℂ)) metric ⟨metricScalarAt metric, metricScalar_smooth metric⟩ z =
      16*(‖z‖^2-1)/(denominator z)^2 := by
  have h := cigar_drift z
  change ΔG metric ⟨metricScalarAt metric, metricScalar_smooth metric⟩ z -
    metric.inner z (gradFun metric potential z) (gradFun metric (metricScalarAt metric) z) = _ at h
  erw [metric.symm z, inner_gradFun, scalar_along_gradient, cigar_scalar] at h
  linear_combination h
-- END READER cigar_laplacian

def dilation (t : ℝ) (z : ℂ) : ℂ := Real.exp (-2*t) • z

-- BEGIN READER dilation_velocity
theorem dilation_velocity (t : ℝ) (z : ℂ) :
    HasDerivAt (fun s => dilation s z) (gradFun metric potential (dilation t z) : ℂ) t := by
  have ht := (((hasDerivAt_id t).const_mul (-2)).exp.smul_const z)
  apply ht.congr_deriv
  rw [potential_gradient]
  simp [dilation]
  ring
-- END READER dilation_velocity

-- BEGIN READER pulled_metric
theorem pulled_metric (t : ℝ) (z v w : ℂ) :
    metric.inner (dilation t z) (Real.exp (-2*t) • v)
      (Real.exp (-2*t) • w) = inner ℝ v w/(Real.exp (4*t)+‖z‖^2) := by
  rw [cigar_inner, real_inner_smul_left, real_inner_smul_right]
  simp only [denominator, dilation, norm_smul, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), mul_pow]
  have hi : Real.exp (-2*t)^2 * Real.exp (4*t) = 1 := by
    rw [sq, ← Real.exp_add, ← Real.exp_add, show -2*t + -2*t + 4*t = 0 by ring, Real.exp_zero]
  have hp : 0 < 1 + (Real.exp (-2*t))^2 * ‖z‖^2 := by positivity
  have hq : 0 < Real.exp (4*t)+‖z‖^2 := by positivity
  field_simp [hp.ne', hq.ne']
  ring_nf at hi ⊢
  linear_combination inner ℝ v w * hi
-- END READER pulled_metric


-- BEGIN READER dilation_tangent
theorem dilation_tangent (t : ℝ) (z v : ℂ) :
    fderiv ℝ (dilation t) z v = Real.exp (-2*t) • v := by
  have hd := (hasFDerivAt_id (𝕜 := ℝ) z).const_smul (Real.exp (-2*t))
  erw [hd.fderiv]
  rfl
-- END READER dilation_tangent

-- BEGIN READER intrinsic_profile
theorem intrinsic_profile (z : ℂ) (ρ : ℝ) (hr : ‖z‖ = Real.sinh ρ) :
    metricScalarAt metric z = 4/(Real.cosh ρ)^2 ∧
    normGradSqFun metric potential z = 4*(Real.tanh ρ)^2 := by
  rw [cigar_scalar, normGradSqFun_def, potential_speed, denominator, hr,
      Real.tanh_eq_sinh_div_cosh, div_pow, Real.cosh_sq']
  constructor <;> ring
-- END READER intrinsic_profile

-- BEGIN READER scaled_constant
theorem scaled_constant (c : ℝ) (hc : 0 < c) (z : ℂ) :
    metricScalarAt (scaleMetric c hc metric) z +
      normGradSqFun (scaleMetric c hc metric) potential z = 4/c := by
  rw [metricScalarAt_scaleMetric, normGradSqFun_scaleMetric, ← mul_add,
    normGradSqFun_def, cigar_constant]
  ring
-- END READER scaled_constant

-- BEGIN READER pole_scale
theorem pole_scale (z : ℂ) :
    metricScalarAt (scaleMetric 4 (by norm_num) metric) z =
      1/denominator z ∧
    normGradSqFun (scaleMetric 4 (by norm_num) metric) potential z =
      ‖z‖^2/denominator z := by
  rw [metricScalarAt_scaleMetric, normGradSqFun_scaleMetric, normGradSqFun_def,
    cigar_scalar, potential_speed]
  constructor <;> ring
-- END READER pole_scale

end RicciFlow.Geometry.CigarPotential
