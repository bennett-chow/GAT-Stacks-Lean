/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import DifferentialGeometry.Geometry.Curvature.Conformal
import DifferentialGeometry.Geometry.Metric.RicciSoliton.Models
import DifferentialGeometry.Geometry.Connection.LeviCivita.Christoffel.Euclidean
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Tactic

/-! # Sectional curvature of a conformal metric on the complex plane -/
noncomputable section
namespace RicciFlow.Geometry.ConformalPlane
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Tensor.Coordinates
open Bundle Manifold
open scoped Manifold ContDiff Laplacian RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- In a Euclidean vector space the metric Hessian is the ordinary second derivative. -/
-- BEGIN READER euclidean_hessian
theorem euclidean_hessian {f : E → ℝ} (hf : ContDiff ℝ 2 f) (x v w : E) :
    hessFun (I := 𝓘(ℝ, E)) (euclideanMetric (E := E)) f x v w =
      fderiv ℝ (fderiv ℝ f) x v w := by
  let b := centeredChartTangentBasis (I := 𝓘(ℝ, E)) x
  let ordinary : E →ₗ[ℝ] E →ₗ[ℝ] ℝ := (ContinuousLinearMap.coeLM ℝ).comp
    (fderiv ℝ (fderiv ℝ f) x).toLinearMap
  suffices h : hessFun (I := 𝓘(ℝ, E)) (euclideanMetric (E := E)) f x = ordinary by
    rw [h]
    rfl
  apply Module.Basis.ext b
  intro i
  apply Module.Basis.ext b
  intro j
  change hessFun (I := 𝓘(ℝ, E)) _ f x (centeredChartTangentBasis x i)
    (centeredChartTangentBasis x j) = _
  rw [hessFun_basis_apply, chartHessianTensor_def, chartIteratedPartialDeriv_def]
  have hs : scalarOnE (I := 𝓘(ℝ, E)) x f = f := by
    funext y
    rw [scalarOnE_def, extChartAt_model_space_eq_id]
    rfl
  simp only [hs, chartChristoffel_euclideanMetric, Pi.zero_apply, zero_mul,
    Finset.sum_const_zero, sub_zero]
  have hx : (extChartAt 𝓘(ℝ, E) x) x = x := by
    rw [extChartAt_model_space_eq_id]
    rfl
  rw [hx]
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) x :=
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiable (by decide)) x
  have hsecond := hdf.hasFDerivAt.clm_apply (hasFDerivAt_const (chartModelBasis E j) x)
  unfold partialDeriv
  rw [hsecond.fderiv]
  simp [ordinary, b, centeredChartTangentBasis_apply, centeredChartTangentEquiv_symm_apply]
  rfl
-- END READER euclidean_hessian

/-- The sectional curvature of a conformal plane is minus its flat Laplacian
multiplied by the reciprocal metric factor. -/
-- BEGIN READER conformal_plane_curvature
theorem conformal_plane_curvature (f : ℂ → ℝ) (hf : ContDiff ℝ ∞ f) (x : ℂ) :
    Riemannian.sectionalCurvature
      (conformalMetricOfContDiff (euclideanMetric (E := ℂ)) f hf.contMDiff)
      x (Real.exp (-f x) • (1 : ℂ)) (Real.exp (-f x) • Complex.I) =
      -Real.exp (-(2*f x)) * (Δ f) x := by
  let g := euclideanMetric (E := ℂ)
  have h1 : g.inner x (1 : ℂ) (1 : ℂ) = 1 := by
    change inner ℝ (1 : ℂ) 1 = 1
    simp
  have hI : g.inner x Complex.I Complex.I = 1 := by
    change inner ℝ Complex.I Complex.I = 1
    simp
  have horth : g.inner x (1 : ℂ) Complex.I = 0 := by
    change inner ℝ (1 : ℂ) Complex.I = 0
    simp [real_inner_eq_re_inner ℂ, RCLike.inner_apply]
  have flat : Riemannian.sectionalCurvature g x (1 : ℂ) Complex.I = 0 := by
    rw [Riemannian.sectionalCurvature_eq_metricRm04StandardAt_of_unit_orthogonal
      g x _ _ h1 hI horth]
    change metricRm04At g x (vec4 (1 : ℂ) Complex.I Complex.I (1 : ℂ)) = 0
    rw [euclideanMetric_metricRm04At_eq_zero]
    rfl
  have gram : (mvfderiv (I := 𝓘(ℝ, ℂ)) f x (1 : ℂ))^2 +
      (mvfderiv (I := 𝓘(ℝ, ℂ)) f x Complex.I)^2 =
      g.inner x (gradFun g f x) (gradFun g f x) := by
    erw [← inner_gradFun g f x (1 : ℂ), ← inner_gradFun g f x Complex.I]
    let V : ℂ := gradFun g f x
    change (inner ℝ V 1)^2 + (inner ℝ V Complex.I)^2 = inner ℝ V V
    rw [real_inner_self_eq_norm_sq, Complex.sq_norm]
    simp [real_inner_eq_re_inner ℂ, RCLike.inner_apply, Complex.normSq_apply]
    ring
  erw [sectionalCurvature_conformalMetric_of_unit_orthogonal g f hf.contMDiff x _ _ h1 hI horth,
      flat, euclidean_hessian (hf.of_le (by norm_num)) x,
      euclidean_hessian (hf.of_le (by norm_num)) x]
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane f]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination Real.exp (-(2*f x)) * gram
-- END READER conformal_plane_curvature


/-- A positive quadratic conformal factor, covering the branch graph and the cigar. -/
def quadratic (a b : ℝ) (z : ℂ) : ℝ := a + b*‖z‖^2

private theorem quadratic_pos {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (z : ℂ) :
    0 < quadratic a b z := add_pos_of_pos_of_nonneg ha (mul_nonneg hb (sq_nonneg _))

def logarithmicScale (α a b : ℝ) (z : ℂ) : ℝ := (α/2) * Real.log (quadratic a b z)

theorem logarithmicScale_smooth (α : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    ContDiff ℝ ∞ (logarithmicScale α a b) := by
  unfold logarithmicScale
  apply ContDiff.mul contDiff_const
  apply ContDiff.log
  · exact contDiff_const.add (contDiff_const.mul (contDiff_norm_sq ℝ))
  · exact fun z => (quadratic_pos ha hb z).ne'

private theorem quadratic_differential (a b : ℝ) (z : ℂ) :
    HasFDerivAt (quadratic a b) ((2*b) • innerSL ℝ z) z := by
  have h := (((hasStrictFDerivAt_norm_sq z).hasFDerivAt).const_mul b).const_add a
  apply h.congr_fderiv
  ext v
  simp [two_smul]
  ring

theorem logarithmicScale_directional (α : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (z v : ℂ) :
    fderiv ℝ (logarithmicScale α a b) z v =
      α*b*inner ℝ z v / quadratic a b z := by
  have h := (((Real.hasDerivAt_log (quadratic_pos ha hb z).ne').comp_hasFDerivAt z
    (quadratic_differential a b z)).const_mul (α/2)).fderiv
  unfold logarithmicScale
  simp only [Function.comp_apply] at h
  rw [h]
  simp [div_eq_mul_inv]
  ring

private theorem logarithmicScale_second (α : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (z v : ℂ) :
    fderiv ℝ (fderiv ℝ (logarithmicScale α a b)) z v v =
      α*b*‖v‖^2/(quadratic a b z) -
      2*α*b^2*(inner ℝ z v)^2/(quadratic a b z)^2 := by
  let f := logarithmicScale α a b
  have hs := logarithmicScale_smooth α ha hb
  have hd : DifferentiableAt ℝ (fderiv ℝ f) z :=
    ((hs.fderiv_right (m := 1) (by norm_num)).differentiable (by decide)) z
  have hsec := hd.hasFDerivAt.clm_apply (hasFDerivAt_const v z)
  have h1 : ∀ y : ℂ, (fderiv ℝ f y) v = α*b*inner ℝ v y / quadratic a b y := by
    intro y
    rw [logarithmicScale_directional α ha hb, real_inner_comm]
  have hi := (hasDerivAt_inv (quadratic_pos ha hb z).ne').comp_hasFDerivAt z
    (quadratic_differential a b z)
  have q := (((innerSL ℝ v).hasFDerivAt (x := z)).const_mul (α*b)).mul hi
  have h := congrArg (fun d : ℂ →L[ℝ] ℝ => d v) hsec.fderiv
  simp only [h1] at h
  simp only [div_eq_mul_inv, Function.comp_apply] at h q
  erw [q.fderiv] at h
  simp only [coe_innerSL_apply, Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    mul_neg, sub_neg_eq_add, neg_smul, smul_neg, add_apply, neg_apply, smul_apply,
    real_inner_comm v z, smul_eq_mul, inner_self_eq_norm_sq_to_K, Real.ringHom_apply,
    ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply] at h
  change (fderiv ℝ (fderiv ℝ f) z v) v = _
  rw [← h]
  field_simp [(quadratic_pos ha hb z).ne']
  simp [real_inner_eq_re_inner ℂ, RCLike.inner_apply]
  ring_nf
  simp

/-- Apply the Euclidean Laplacian to half the logarithm of a radial quadratic. -/
-- BEGIN READER logarithmicScale_laplacian
theorem logarithmicScale_laplacian (α : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (z : ℂ) :
    (Δ (logarithmicScale α a b)) z = 2*α*a*b/(quadratic a b z)^2 := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    logarithmicScale_second α ha hb]
  have hnorm : (inner ℝ z (1:ℂ))^2 + (inner ℝ z Complex.I)^2 = ‖z‖^2 := by
    rw [Complex.sq_norm]
    simp [real_inner_eq_re_inner ℂ, RCLike.inner_apply, Complex.normSq_apply]
    ring
  simp only [norm_one, one_pow, Complex.norm_I, mul_one]
  field_simp [(quadratic_pos ha hb z).ne']
  unfold quadratic
  linear_combination -2*α*b^2 * hnorm
-- END READER logarithmicScale_laplacian

/-- The conformal metric (a+b|z|²)|dz|² has the indicated Gaussian curvature. -/
-- BEGIN READER quadratic_metric_curvature
theorem quadratic_metric_curvature {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (z : ℂ) :
    let f := logarithmicScale 1 a b
    Riemannian.sectionalCurvature
      (conformalMetricOfContDiff (euclideanMetric (E := ℂ)) f
        (logarithmicScale_smooth 1 ha hb).contMDiff)
      z (Real.exp (-f z) • (1 : ℂ)) (Real.exp (-f z) • Complex.I) =
      -2*a*b/(quadratic a b z)^3 := by
  dsimp only
  erw [conformal_plane_curvature _ (logarithmicScale_smooth 1 ha hb),
    logarithmicScale_laplacian 1 ha hb]
  unfold logarithmicScale
  rw [show -(2*((1:ℝ)/2*Real.log (quadratic a b z))) = -Real.log (quadratic a b z) by ring,
    Real.exp_neg, Real.exp_log (quadratic_pos ha hb z)]
  ring
-- END READER quadratic_metric_curvature

/-- On Hamilton's cigar before rescaling, K(z) = 2/(1+|z|²). -/
-- BEGIN READER cigar_curvature
theorem cigar_curvature (z : ℂ) :
    let f := logarithmicScale (-1) 1 1
    Riemannian.sectionalCurvature
      (conformalMetricOfContDiff (euclideanMetric (E := ℂ)) f
        (logarithmicScale_smooth (-1) (by norm_num : (0:ℝ)<1) (by norm_num : (0:ℝ)≤1)).contMDiff)
      z (Real.exp (-f z) • (1 : ℂ)) (Real.exp (-f z) • Complex.I) = 2/(1+‖z‖^2) := by
  dsimp only
  erw [conformal_plane_curvature _ (logarithmicScale_smooth _ (by norm_num) (by norm_num)),
    logarithmicScale_laplacian _ (by norm_num) (by norm_num)]
  unfold logarithmicScale
  rw [show -(2*((-1:ℝ)/2*Real.log (quadratic 1 1 z))) = Real.log (quadratic 1 1 z) by ring,
    Real.exp_log (quadratic_pos (by norm_num) (by norm_num) z)]
  unfold quadratic
  field_simp
-- END READER cigar_curvature

#print axioms euclidean_hessian
#print axioms conformal_plane_curvature
#print axioms logarithmicScale_laplacian
#print axioms quadratic_metric_curvature
#print axioms cigar_curvature

end RicciFlow.Geometry.ConformalPlane
