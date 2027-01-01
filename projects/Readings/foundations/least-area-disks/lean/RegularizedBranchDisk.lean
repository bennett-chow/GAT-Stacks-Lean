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
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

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
end

/-! # The graph of a simple branch and its concentrated curvature -/
noncomputable section
namespace RicciFlow.Poincare.BranchDisk
open MeasureTheory
open scoped BigOperators RealInnerProductSpace

abbrev Target := EuclideanSpace ℂ (Fin 2)

def graph (ε : ℝ) (z : ℂ) : Target := WithLp.toLp 2 ![z^2, (ε:ℂ)*z]

def velocity (ε : ℝ) (z : ℂ) : Target := WithLp.toLp 2 ![2*z, (ε:ℂ)]

-- BEGIN READER graph_hasDerivAt
theorem graph_hasDerivAt (ε : ℝ) (z : ℂ) : HasDerivAt (graph ε) (velocity ε z) z := by
  let coords (x : ℂ) : Fin 2 → ℂ := ![x^2, (ε:ℂ)*x]
  have h : HasDerivAt coords ![2*z, (ε:ℂ)] z := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · simpa [coords] using (hasDerivAt_id z).fun_pow 2
    · simpa [coords] using (hasDerivAt_id z).const_mul (ε:ℂ)
  exact (PiLp.hasFDerivAt_toLp (𝕜 := ℂ) 2 (coords z)).comp_hasDerivAt z h
-- END READER graph_hasDerivAt

theorem graph_differential (ε : ℝ) (z v : ℂ) :
    (fderiv ℝ (graph ε) z) v = v • velocity ε z := by
  rw [((graph_hasDerivAt ε z).hasFDerivAt.restrictScalars ℝ).fderiv]
  rfl

theorem graph_speed_sq (ε : ℝ) (z v : ℂ) :
    ‖fderiv ℝ (graph ε) z v‖^2 = (4*‖z‖^2+ε^2)*‖v‖^2 := by
  rw [graph_differential, norm_smul, mul_pow, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [velocity, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  ring

-- BEGIN READER graph_injective
theorem graph_injective {ε : ℝ} (hε : 0 < ε) : Function.Injective (graph ε) := by
  intro z y h
  have := congrArg (fun q : Target => q 1) h
  change (ε:ℂ)*z = (ε:ℂ)*y at this
  exact mul_left_cancel₀ (by exact_mod_cast hε.ne') this
-- END READER graph_injective

-- BEGIN READER graph_immersive
theorem graph_immersive {ε : ℝ} (hε : 0 < ε) (z : ℂ) :
    Function.Injective (fderiv ℝ (graph ε) z) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  have eq := graph_speed_sq ε z v
  rw [hv, norm_zero, zero_pow (by decide : 2 ≠ 0)] at eq
  have hG : 0 < 4 * ‖z‖^2 + ε^2 := by positivity
  have sq : ‖v‖^2 = 0 := (mul_eq_zero.mp eq.symm).resolve_left hG.ne'
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp sq)
-- END READER graph_immersive

def metricFactor (ε r : ℝ) : ℝ := 4*r^2 + ε^2

def logScale (ε r : ℝ) : ℝ := Real.log (metricFactor ε r) / 2

private theorem metricFactor_pos {ε : ℝ} (hε : 0 < ε) (r : ℝ) : 0 < metricFactor ε r := by
  unfold metricFactor
  positivity

theorem logScale_derivative {ε : ℝ} (hε : 0 < ε) (r : ℝ) :
    HasDerivAt (logScale ε) (4*r / metricFactor ε r) r := by
  have d := (((hasDerivAt_id r).fun_pow 2).const_mul 4).add_const (ε^2)
  have h := ((Real.hasDerivAt_log (metricFactor_pos hε r).ne').comp r d).div_const 2
  apply h.congr_deriv
  dsimp [metricFactor]
  ring

/-- Excess in the positive boundary turn, measured in turns of 2π. -/
def excess (ε r : ℝ) : ℝ := r * deriv (logScale ε) r

theorem excess_eq {ε : ℝ} (hε : 0 < ε) (r : ℝ) :
    excess ε r = 4*r^2 / metricFactor ε r := by
  rw [excess, (logScale_derivative hε r).deriv]
  ring

theorem excess_hasDerivAt {ε : ℝ} (hε : 0 < ε) (r : ℝ) :
    HasDerivAt (excess ε) (8*r*ε^2/(metricFactor ε r)^2) r := by
  have h := ((hasDerivAt_id r).fun_pow 2).const_mul 4
  have q := h.div (h.add_const (ε^2)) (metricFactor_pos hε r).ne'
  rw [show excess ε = (fun u => 4*u^2 / metricFactor ε u) from funext (excess_eq hε)]
  apply q.congr_deriv
  dsimp [metricFactor]
  ring

/-- Gaussian curvature in a radial conformal metric.
Here the operator applied to logScale is the Euclidean radial Laplacian at r>0. -/
def radialCurvature (ε r : ℝ) : ℝ :=
  -deriv (excess ε) r / (r * metricFactor ε r)

theorem radialCurvature_eq {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r) :
    radialCurvature ε r = -8*ε^2/(metricFactor ε r)^3 := by
  rw [radialCurvature, (excess_hasDerivAt hε r).deriv]
  field_simp [hr.ne', (metricFactor_pos hε r).ne']

/-- The curvature integral in polar coordinates uses the actual conformal area factor. -/
def curvatureInside (ε R : ℝ) : ℝ :=
  2 * Real.pi * ∫ r in (0:ℝ)..R, radialCurvature ε r * (r * metricFactor ε r)

theorem curvatureInside_eq {ε : ℝ} (hε : 0 < ε) (R : ℝ) :
    curvatureInside ε R = -2*Real.pi * (4*R^2/metricFactor ε R) := by
  have integrand (r : ℝ) : radialCurvature ε r * (r*metricFactor ε r) =
      -(8*r*ε^2/(metricFactor ε r)^2) := by
    by_cases hr : r = 0
    · simp [hr]
    · rw [radialCurvature, (excess_hasDerivAt hε r).deriv]
      field_simp [hr, (metricFactor_pos hε r).ne']
  have hc : Continuous (fun r => -(8*r*ε^2/(metricFactor ε r)^2)) := by
    apply Continuous.neg
    apply Continuous.div
    · fun_prop
    · unfold metricFactor
      fun_prop
    · intro r
      exact pow_ne_zero _ (metricFactor_pos hε r).ne'
  unfold curvatureInside
  simp_rw [integrand]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun r => -excess ε r) (fun r _ => (excess_hasDerivAt hε r).neg)
    (hc.intervalIntegrable 0 R)]
  rw [excess_eq hε, excess_eq hε]
  ring

-- BEGIN READER half_defect
theorem half_defect {ε : ℝ} (hε : 0 < ε) :
    curvatureInside ε (ε/2) = -Real.pi := by
  rw [curvatureInside_eq hε]
  unfold metricFactor
  field_simp
  ring
-- END READER half_defect


/-- The boundary turn uses the inward conormal of the disk and counterclockwise orientation. -/
def rimTurn (ε R : ℝ) : ℝ := 2 * Real.pi * (1 + excess ε R)

-- BEGIN READER gauss_bonnet_disk
theorem gauss_bonnet_disk {ε : ℝ} (hε : 0 < ε) (R : ℝ) :
    curvatureInside ε R + rimTurn ε R = 2*Real.pi := by
  rw [curvatureInside_eq hε, rimTurn, excess_eq hε]
  ring
-- END READER gauss_bonnet_disk

-- BEGIN READER curvatureInside_limit
theorem curvatureInside_limit {R : ℝ} (hR : 0 < R) :
    Filter.Tendsto (fun ε => curvatureInside ε R) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (-2*Real.pi)) := by
  have hc : ContinuousAt (fun ε : ℝ => -2*Real.pi*(4*R^2/metricFactor ε R)) 0 := by
    apply ContinuousAt.const_mul
    apply ContinuousAt.div continuousAt_const
    · unfold metricFactor
      fun_prop
    · simp [metricFactor, hR.ne']
  have ht := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have hloc : (fun ε => curvatureInside ε R) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
      (fun ε => -2*Real.pi*(4*R^2/metricFactor ε R)) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact curvatureInside_eq hε R
  simpa [metricFactor, hR.ne'] using ht.congr' hloc.symm
-- END READER curvatureInside_limit

/-- On any annulus kept away from the branch, the integrated curvature tends to zero. -/
-- BEGIN READER annulus_limit
theorem annulus_limit {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Filter.Tendsto (fun ε => curvatureInside ε b - curvatureInside ε a)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  simpa only [sub_self] using (curvatureInside_limit hb).sub (curvatureInside_limit ha)
-- END READER annulus_limit

-- BEGIN READER disk_area
theorem disk_area (ε R : ℝ) :
    2*Real.pi * (∫ r in (0:ℝ)..R, r * metricFactor ε r) =
      Real.pi * (2*R^4 + ε^2*R^2) := by
  have h (r : ℝ) : HasDerivAt (fun t : ℝ => t^4 + ε^2*t^2/2) (r*metricFactor ε r) r := by
    apply (((hasDerivAt_id r).fun_pow 4).add
      ((((hasDerivAt_id r).fun_pow 2).const_mul (ε^2)).div_const 2)).congr_deriv
    dsimp [metricFactor]
    ring
  have hc : Continuous (fun r => r * metricFactor ε r) := by unfold metricFactor; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => h r) (hc.intervalIntegrable 0 R)]
  ring
-- END READER disk_area


/-- The inner product is the first fundamental form of the actual graph. -/
theorem graph_inner (ε : ℝ) (z v w : ℂ) :
    inner ℝ ((fderiv ℝ (graph ε) z) v) ((fderiv ℝ (graph ε) z) w) =
      (4*‖z‖^2+ε^2) * inner ℝ v w := by
  have h := graph_speed_sq ε z (v+w)
  rw [map_add, norm_add_sq_real, norm_add_sq_real,
    graph_speed_sq ε z v, graph_speed_sq ε z w] at h
  linear_combination h/2

open RicciFlow.Geometry.ConformalPlane
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open scoped Manifold ContDiff

/-- The metric induced by the graph, written in its conformal coordinate on ℂ. -/
def graphMetric {ε : ℝ} (hε : 0 < ε) : SmoothRiemannianMetric 𝓘(ℝ, ℂ) ℂ :=
  conformalMetricOfContDiff (euclideanMetric (E := ℂ)) (logarithmicScale 1 (ε^2) 4)
    (logarithmicScale_smooth 1 (sq_pos_of_pos hε) (by norm_num)).contMDiff

-- BEGIN READER graphMetric_inner
theorem graphMetric_inner {ε : ℝ} (hε : 0 < ε) (z v w : ℂ) :
    (graphMetric hε).inner z v w =
      inner ℝ (fderiv ℝ (graph ε) z v) (fderiv ℝ (graph ε) z w) := by
  rw [graph_inner, graphMetric]
  erw [conformalMetricOfContDiff_inner, euclideanMetric_inner]
  unfold logarithmicScale
  rw [show 2*((1:ℝ)/2 * Real.log (quadratic (ε^2) 4 z)) = Real.log (quadratic (ε^2) 4 z) by ring,
    Real.exp_log (by unfold quadratic; positivity)]
  change (ε^2 + 4*‖z‖^2) * inner ℝ v w = (4*‖z‖^2 + ε^2) * inner ℝ v w
  rw [add_comm]
-- END READER graphMetric_inner

/-- Actual sectional curvature of the graph, including at the branch of its projection. -/
-- BEGIN READER graphMetric_curvature
theorem graphMetric_curvature {ε : ℝ} (hε : 0 < ε) (z : ℂ) :
    Riemannian.sectionalCurvature (graphMetric hε) z (1:ℂ) Complex.I =
      -8*ε^2/(4*‖z‖^2+ε^2)^3 := by
  have h := quadratic_metric_curvature (sq_pos_of_pos hε) (by norm_num : (0:ℝ) ≤ 4) z
  dsimp only at h
  erw [Riemannian.sectionalCurvature_smul_smul _ _ (Real.exp_ne_zero _) (Real.exp_ne_zero _)] at h
  unfold graphMetric
  erw [h]
  unfold quadratic
  ring
-- END READER graphMetric_curvature

/-- Integrate the sectional curvature of the graph in its induced polar area. -/
-- BEGIN READER integrated_graphMetric_curvature
theorem integrated_graphMetric_curvature {ε : ℝ} (hε : 0 < ε) {R : ℝ} (hR : 0 ≤ R) :
    2*Real.pi * (∫ r in (0:ℝ)..R,
      Riemannian.sectionalCurvature (graphMetric hε) (r:ℂ) (1:ℂ) Complex.I *
        (r*metricFactor ε r)) = -2*Real.pi*(4*R^2/metricFactor ε R) := by
  rw [← curvatureInside_eq hε R]
  unfold curvatureInside
  congr 1
  apply intervalIntegral.integral_congr
  intro r hr
  rw [Set.uIcc_of_le hR] at hr
  dsimp only
  erw [graphMetric_curvature hε, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr.1]
  by_cases hz : r=0
  · simp [hz]
  · rw [radialCurvature_eq hε (lt_of_le_of_ne hr.1 (Ne.symm hz))]
    rfl
-- END READER integrated_graphMetric_curvature

#print axioms graph_hasDerivAt
#print axioms graph_injective
#print axioms graph_immersive
#print axioms graphMetric_inner
#print axioms graphMetric_curvature
#print axioms integrated_graphMetric_curvature
#print axioms half_defect
#print axioms curvatureInside_limit
#print axioms annulus_limit
#print axioms disk_area
#print axioms gauss_bonnet_disk

end RicciFlow.Poincare.BranchDisk
end
