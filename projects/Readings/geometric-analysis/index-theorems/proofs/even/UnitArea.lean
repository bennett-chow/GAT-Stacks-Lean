import IndexTheory.Integration.LinearSphereIntegral
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import IndexTheory.Integration.EuclideanVolumeForm
import IndexTheory.Integration.TopFormIntegral
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Euclidean
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import IndexTheory.Topology.BallBoundaryOrientation
import IndexTheory.Integration.EuclideanBallIntegral
import IndexTheory.Integration.SmoothDomainStokes
import IndexTheory.Integration.TopFormChangeVariables
import IndexTheory.Topology.LinearSphereOrientation
import IndexTheory.Integration.SphereRadialIntegral

/-! Generalization of the corresponding IndexTheory arguments in the pinned Forms source. -/

/-! # Euclidean volume calibration for top-form integration -/
noncomputable section
open Manifold Set Metric MeasureTheory
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Integral.Measure

namespace IndexTheory
variable {n : ℕ} [NeZero n]
private local instance : MeasurableSpace (EuclideanSpace ℝ (Fin (n+1))) := borel _
private local instance : BorelSpace (EuclideanSpace ℝ (Fin (n+1))) := ⟨rfl⟩

def sphereArea (n : ℕ) : ℝ :=
  ((n:ℝ)+1) * (volume : Measure (EuclideanSpace ℝ (Fin (n+1)))).real (ball 0 1)

theorem sphereArea_pos (n : ℕ) : 0 < sphereArea n := by
  unfold sphereArea
  apply mul_pos (by positivity)
  exact ENNReal.toReal_pos (measure_ball_pos volume _ zero_lt_one).ne' measure_ball_lt_top.ne

omit [NeZero n] in
/-- Volume calibration for the constant determinant. -/
theorem integralTopFormOn_constant_unitBall_general
    (b : OrthonormalBasis (Fin (n+1)) ℝ (EuclideanSpace ℝ (Fin (n+1)))) :
    integralTopFormOn euclideanMetric
      (ManifoldOrientation.modelSpace b.toBasis.orientation (by simp))
      (DifferentialForm.constant b.toBasis.continuousDet)
      (closedBall (0 : EuclideanSpace ℝ (Fin (n+1))) 1) = (volume : Measure (EuclideanSpace ℝ (Fin (n+1)))).real (ball 0 1) := by
  rw [← metricVolumeForm_euclidean b]
  simp only [integralTopFormOn, topFormDensity_volumeForm,
    riemannianVolumeMeasure_euclideanMetric]
  change (∫ _ in closedBall (0 : EuclideanSpace ℝ (Fin (n+1))) 1, (1 : ℝ) ∂volume) = _
  rw [integral_const]
  simp [measureReal_def, Measure.addHaar_closedBall_eq_addHaar_ball]

end IndexTheory
end

/-! # The oriented radial spatial form integrates to the sphere area on the actual unit sphere -/
noncomputable section
open Set Metric Manifold Module Bundle
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry.Boundary
open DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary

namespace IndexTheory
variable {n : ℕ} [NeZero n]
private local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n+1))) = n+1) := ⟨by simp⟩

/-- Exact unit-sphere normalization, using its outward-normal-first
orientation and any auxiliary Riemannian metric for the top-form integral. -/
theorem integralTopForm_radial_unitSphere_general
    (q : SmoothRiemannianMetric (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1)) :
    integralTopForm q (sphereOrientation n (Nat.pos_of_ne_zero (NeZero.ne n)))
      (DifferentialForm.pullback
        (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1 → EuclideanSpace ℝ (Fin (n+1)))
        contMDiff_coe_sphere
        (DifferentialForm.radial (EuclideanSpace.basisFun (Fin (n+1)) ℝ).toBasis.continuousDet)) =
      sphereArea n := by
  let K := closedBall (0 : EuclideanSpace ℝ (Fin (n+1))) 1
  let C := unitClosedBallAtlas n
  let _ := C.toChartedSpace
  let _ := C.isManifold
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let e := EuclideanSpace.basisFun (Fin (n+1)) ℝ
  let o := ManifoldOrientation.modelSpace e.toBasis.orientation (by simp)
  let α := DifferentialForm.radial e.toBasis.continuousDet
  let F := C.closedBallBoundaryDiffeomorph
  let β := DifferentialForm.pullback
    ((Subtype.val : K → EuclideanSpace ℝ (Fin (n+1))) ∘ boundaryInclusion (𝓡∂ (n+1)) K)
    (C.contMDiff_subtype_val.comp boundaryInclusion_contMDiff) α
  have hStokes := C.integralTopFormOn_exteriorDerivative_eq_boundary
    (isCompact_closedBall _ _) euclideanMetric o α
  have hbulk : integralTopFormOn euclideanMetric o (DifferentialForm.exteriorDerivative α) K =
      sphereArea n := by
    rw [DifferentialForm.exteriorDerivative_radial]
    simp only [integralTopFormOn, topFormDensity_smul]
    rw [MeasureTheory.integral_const_mul]
    change (n+1 : ℝ) * integralTopFormOn euclideanMetric o
      (DifferentialForm.constant e.toBasis.continuousDet) K = _
    rw [integralTopFormOn_constant_unitBall_general e]
    rfl
  have hchange := integralTopForm_pullback q (inducedMetric (C.inducedMetric euclideanMetric))
    F (sphereOrientation n (Nat.pos_of_ne_zero (NeZero.ne n)))
    (boundaryOrientation (C.inducedMetric euclideanMetric) (C.orientation o))
    (C.closedBallBoundaryDiffeomorph_preservesOrientation (Nat.pos_of_ne_zero (NeZero.ne n))) β
  have hp : DifferentialForm.pullback F F.contMDiff β =
      DifferentialForm.pullback
        (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1 → EuclideanSpace ℝ (Fin (n+1)))
        contMDiff_coe_sphere α := by
    dsimp only [β]
    rw [← DifferentialForm.pullback_comp]
    rfl
  rw [hp] at hchange
  exact hchange.trans (hStokes.symm.trans hbulk)

end IndexTheory
end

/-! # The determinant-sign integral formula for normalized linear sphere maps -/
noncomputable section
open Set Metric Manifold Module
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.LocalDegree
namespace IndexTheory
variable {n : ℕ} [NeZero n]
private local instance : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (n+1))) = n+1) := ⟨by simp⟩

/-- The normalized radial form on the unit sphere integrates under x ↦ Ax/‖Ax‖ to sign(det A).
This uses the actual diffeomorphism and orientation, without a degree-integral axiom. -/
theorem integral_normalizedLinearMap_radial_general
    (A : EuclideanSpace ℝ (Fin (n+1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (n+1)))
    (q : SmoothRiemannianMetric (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1)) :
    integralTopForm q (sphereOrientation n (Nat.pos_of_ne_zero (NeZero.ne n)))
      (DifferentialForm.pullback (linearSphereDiffeomorph (n := n) (m := n) A)
        (linearSphereDiffeomorph (n := n) (m := n) A).contMDiff
        ((1 / (sphereArea n)) • DifferentialForm.pullback
          (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1 → EuclideanSpace ℝ (Fin (n+1)))
          contMDiff_coe_sphere
          (DifferentialForm.radial (EuclideanSpace.basisFun (Fin (n+1)) ℝ).toBasis.continuousDet))) =
      (SignType.sign (LinearMap.det A.toLinearMap) : ℝ) := by
  rw [integralTopForm_linearSphereDiffeomorph, integralTopForm_smul,
    integralTopForm_radial_unitSphere_general]
  have ha := sphereArea_pos n
  field_simp

end IndexTheory
end
