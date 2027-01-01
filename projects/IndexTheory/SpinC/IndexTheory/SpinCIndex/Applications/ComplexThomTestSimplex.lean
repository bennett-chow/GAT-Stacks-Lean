import IndexTheory.SpinCIndex.Applications.ComplexCutoffRelativeClass
import IndexTheory.SpinCIndex.Applications.ComplexCutoffIntegral
import IndexTheory.DeRham.OrientedBallIntegral
import IndexTheory.Topology.LinearModelOrientation
import IndexTheory.SpinCIndex.Applications.RelativeIntegrationEvaluation

/-!
# A positive complex relative test cycle with actual curvature integral one

The coordinates are the standard basis `(1,i)`, followed by positive dilation
by eight. This puts the entire radius-two support strictly inside the actual
oriented simplex. Its faces lie in the original exterior and its coefficient-one
relative class pairs with the fixed flat curvature class to exactly `+1`.
No integral Thom coefficient-image equality or global gluing is assumed or proved.
-/

noncomputable section
open Bundle Set Filter Topology DifferentialGeometry Module
open scoped Manifold ContDiff
namespace IndexTheory.SpinCIndex.ComplexThomTestSimplex
open IndexTheory.DeRham ComplexCutoffForm ComplexCutoffIntegral

/-- The actual standard positively oriented complex coordinates. -/
def complexCoordinates : (Fin 2 → ℝ) ≃L[ℝ] ℂ :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.trans
    Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv

theorem complexCoordinates_apply (v : Fin 2 → ℝ) :
    complexCoordinates v = v 0 + v 1 * Complex.I :=
  Complex.orthonormalBasisOneI_repr_symm_apply _

theorem complexCoordinates_orientation :
    Orientation.map (Fin 2) complexCoordinates.toLinearEquiv
      (Pi.basisFun ℝ (Fin 2)).orientation =
        Complex.orthonormalBasisOneI.toBasis.orientation := by
  rw [← Basis.orientation_map]
  congr 1

/-- A fixed positive dilation makes the original radius-two support lie well inside the test simplex. -/
def dilation : (Fin 2 → ℝ) ≃L[ℝ] (Fin 2 → ℝ) :=
  (LinearEquiv.smulOfNeZero ℝ (Fin 2 → ℝ) 8 (by norm_num)).toContinuousLinearEquiv

def largeCoordinates : (Fin 2 → ℝ) ≃L[ℝ] ℂ := dilation.trans complexCoordinates

theorem largeCoordinates_orientation :
    Orientation.map (Fin 2) largeCoordinates.toLinearEquiv
      (Pi.basisFun ℝ (Fin 2)).orientation =
        Complex.orthonormalBasisOneI.toBasis.orientation := by
  have hL : Orientation.map (Fin 2) dilation.toLinearEquiv
      (Pi.basisFun ℝ (Fin 2)).orientation = (Pi.basisFun ℝ (Fin 2)).orientation := by
    apply (Orientation.map_eq_iff_det_pos _ _ (by simp)).mpr
    change 0 < LinearMap.det ((8 : ℝ) • (LinearMap.id : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)))
    rw [LinearMap.det_smul, LinearMap.det_id, mul_one]
    positivity
  change Orientation.map (Fin 2) (dilation.toLinearEquiv.trans complexCoordinates.toLinearEquiv) _ = _
  rw [← DifferentialGeometry.VectorBundle.map_orientation_trans_between, hL]
  exact complexCoordinates_orientation

def complexOrientation : ManifoldOrientation 𝓘(ℝ, ℂ) ℂ 2 :=
  ManifoldOrientation.modelSpace Complex.orthonormalBasisOneI.toBasis.orientation
    (by simpa using Module.finrank_eq_card_basis Complex.orthonormalBasisOneI.toBasis)

/-- A genuine whole-plane positive oriented ball parameter, fixed by its actual coordinates. -/
def largeBallParam : OrientedBallParam 1 complexOrientation where
  domain := Set.univ
  isOpen_domain := isOpen_univ
  closedBall_subset := subset_univ _
  tauMap_mem := fun _ _ => mem_univ _
  toFun := largeCoordinates
  contMDiffOn := largeCoordinates.contDiff.contMDiff.contMDiffOn
  injOn := largeCoordinates.injective.injOn
  isOpen_image := fun _ _ h => largeCoordinates.toHomeomorph.isOpenMap _ h
  orientation_eq := fun y _ => ⟨largeCoordinates, by
    intro v
    rw [mfderiv_eq_fderiv, largeCoordinates.hasFDerivAt.fderiv]
    rfl, largeCoordinates_orientation⟩

theorem largeCoordinates_apply (v : Fin 2 → ℝ) :
    largeCoordinates v = (8 : ℝ) • ((v 0 : ℂ) + (v 1 : ℂ) * Complex.I) := by
  change complexCoordinates ((8 : ℝ) • v) = _
  rw [map_smul, complexCoordinates_apply]

theorem largeCoordinates_symm_re (z : ℂ) : largeCoordinates.symm z 0 = z.re / 8 := by
  have h := congrArg Complex.re (largeCoordinates.apply_symm_apply z)
  rw [largeCoordinates_apply] at h
  rw [Complex.smul_re, smul_eq_mul] at h
  simp only [Complex.add_re, Complex.ofReal_re,
    Complex.mul_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero,
    zero_mul, sub_zero, add_zero] at h
  linarith

theorem largeCoordinates_symm_im (z : ℂ) : largeCoordinates.symm z 1 = z.im / 8 := by
  have h := congrArg Complex.im (largeCoordinates.apply_symm_apply z)
  rw [largeCoordinates_apply] at h
  rw [Complex.smul_im, smul_eq_mul] at h
  simp only [Complex.add_im, Complex.ofReal_im,
    Complex.mul_im, Complex.ofReal_re, Complex.I_re, Complex.I_im, mul_zero,
    mul_one, add_zero, zero_add] at h
  linarith

theorem norm_largeCoordinates_symm_le (z : ℂ) : ‖largeCoordinates.symm z‖ ≤ ‖z‖ / 8 := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  fin_cases i
  · change ‖largeCoordinates.symm z 0‖ ≤ ‖z‖ / 8
    rw [largeCoordinates_symm_re, Real.norm_eq_abs, abs_div, abs_of_pos (by norm_num : (0:ℝ)<8)]
    exact div_le_div_of_nonneg_right (Complex.abs_re_le_norm z) (by norm_num)
  · change ‖largeCoordinates.symm z 1‖ ≤ ‖z‖ / 8
    rw [largeCoordinates_symm_im, Real.norm_eq_abs, abs_div, abs_of_pos (by norm_num : (0:ℝ)<8)]
    exact div_le_div_of_nonneg_right (Complex.abs_im_le_norm z) (by norm_num)

theorem closedBall_subset_largeBall : Metric.closedBall (0 : ℂ) 2 ⊆
    largeBallParam.toFun '' Metric.ball (0 : Fin 2 → ℝ) (3 / 8) := by
  intro z hz
  have hn : ‖z‖ ≤ 2 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hz
  refine ⟨largeCoordinates.symm z, ?_, largeCoordinates.apply_symm_apply z⟩
  rw [Metric.mem_ball, dist_zero_right]
  have h := norm_largeCoordinates_symm_le z
  linarith

theorem curvatureForm_support_subset_closedBall : formTSupport curvatureForm ⊆
    Metric.closedBall (0 : ℂ) 2 := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro z hz
  by_contra h
  have hn : 2 < ‖z‖ := by
    simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using h
  exact hz (ComplexCutoffRelativeClass.curvatureForm_vanishes_exterior z hn)

theorem curvatureForm_integral_largeSimplex : integralSimplex curvatureForm largeBallParam.simplex = 1 := by
  have h := largeBallParam.integralTopForm_eq_integralSimplex euclideanMetric
    (r := 3 / 8) (by norm_num) curvatureForm
    (curvatureForm_support_subset_closedBall.trans closedBall_subset_largeBall)
  exact h.symm.trans curvatureForm_integral

theorem largeSimplex_faces_in_exterior (i : Fin 3) (x : stdSimplexAff 1) :
    (largeBallParam.simplex.face i).val x ∈ ComplexCutoffRelativeClass.exterior := by
  change 2 < ‖(largeBallParam.simplex.face i).val x‖
  by_contra h
  have hn : (largeBallParam.simplex.face i).val x ∈ Metric.closedBall (0 : ℂ) 2 := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using le_of_not_gt h
  obtain ⟨v,hv,heq⟩ := closedBall_subset_largeBall hn
  exact (largeBallParam.simplex_face_not_mem (r := 3 / 8) (by norm_num) i x)
    ⟨v, Metric.ball_subset_closedBall hv, heq⟩

theorem largeSimplex_mem_relCycles :
    Finsupp.single largeBallParam.simplex (1 : ℝ) ∈
      locRelCycles 𝓘(ℝ, ℂ) (ComplexCutoffRelativeClass.exterior : Set ℂ) 2 := by
  rw [mem_locRelCycles_succ, smoothBoundary_single, one_smul, simplexBoundary]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
  exact single_mem_locChainsIn (largeSimplex_faces_in_exterior i) 1

/-- The actual coefficient-one relative test cycle in the original smooth chain model. -/
def testRelativeCycle : relHomology 𝓘(ℝ, ℂ) ℂ (ComplexCutoffRelativeClass.exterior : Set ℂ) 2 :=
  locRelHomologyEquiv _ _ 2 (locRelClass _ _ 2
    ⟨Finsupp.single largeBallParam.simplex 1,largeSimplex_mem_relCycles⟩)

/-- The fixed flat relative class evaluates to +1 on an ACTUAL positively oriented relative cycle. -/
theorem curvatureRelativeClass_pairing_one :
    relKroneckerPairing 𝓘(ℝ, ℂ) ℂ (ComplexCutoffRelativeClass.exterior : Set ℂ) 2
      ComplexCutoffRelativeClass.curvatureRelativeClass testRelativeCycle = 1 := by
  rw [testRelativeCycle, ComplexCutoffRelativeClass.curvatureRelativeClass,
    RelativeIntegrationEvaluation.integrationClass_pairing_simplex]
  exact curvatureForm_integral_largeSimplex

theorem curvatureRelativeClass_ne_zero : ComplexCutoffRelativeClass.curvatureRelativeClass ≠ 0 := by
  intro h
  have hp := curvatureRelativeClass_pairing_one
  rw [h, map_zero, LinearMap.zero_apply] at hp
  exact zero_ne_one hp

theorem testRelativeCycle_ne_zero : testRelativeCycle ≠ 0 := by
  intro h
  have hp := curvatureRelativeClass_pairing_one
  rw [h, map_zero] at hp
  exact zero_ne_one hp

end IndexTheory.SpinCIndex.ComplexThomTestSimplex
