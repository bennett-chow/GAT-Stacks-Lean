import IndexTheory.Topology.BallBoundaryOrientation
import IndexTheory.Integration.EuclideanBallIntegral
import IndexTheory.Integration.SmoothDomainStokes
import IndexTheory.Integration.TopFormChangeVariables

/-! # The oriented radial three-form integrates to 2π² on the actual unit sphere -/
noncomputable section
open Set Metric Manifold Module Bundle
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry.Boundary
open DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary

namespace IndexTheory
private local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3+1) := ⟨by simp⟩

/-- Exact unit-three-sphere normalization, using its outward-normal-first
orientation and any auxiliary Riemannian metric for the top-form integral. -/
theorem integralTopForm_radial_unitSphere_four
    (q : SmoothRiemannianMetric (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    integralTopForm q (sphereOrientation 3 (by decide))
      (DifferentialForm.pullback
        (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4))
        contMDiff_coe_sphere
        (DifferentialForm.radial (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.continuousDet)) =
      2 * Real.pi ^ 2 := by
  let K := closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1
  let C := unitClosedBallAtlas 3
  let _ := C.toChartedSpace
  let _ := C.isManifold
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let e := EuclideanSpace.basisFun (Fin 4) ℝ
  let o := ManifoldOrientation.modelSpace e.toBasis.orientation (by simp)
  let α := DifferentialForm.radial e.toBasis.continuousDet
  let F := C.closedBallBoundaryDiffeomorph
  let β := DifferentialForm.pullback
    ((Subtype.val : K → EuclideanSpace ℝ (Fin 4)) ∘ boundaryInclusion (𝓡∂ 4) K)
    (C.contMDiff_subtype_val.comp boundaryInclusion_contMDiff) α
  have hStokes := C.integralTopFormOn_exteriorDerivative_eq_boundary
    (isCompact_closedBall _ _) euclideanMetric o α
  have hbulk : integralTopFormOn euclideanMetric o (DifferentialForm.exteriorDerivative α) K =
      2 * Real.pi ^ 2 := by
    rw [DifferentialForm.exteriorDerivative_radial]
    simp only [integralTopFormOn, topFormDensity_smul]
    rw [MeasureTheory.integral_const_mul]
    change (3+1 : ℝ) * integralTopFormOn euclideanMetric o
      (DifferentialForm.constant e.toBasis.continuousDet) K = _
    rw [integralTopFormOn_constant_unitBall_four e]
    ring
  have hchange := integralTopForm_pullback q (inducedMetric (C.inducedMetric euclideanMetric))
    F (sphereOrientation 3 (by decide))
    (boundaryOrientation (C.inducedMetric euclideanMetric) (C.orientation o))
    (C.closedBallBoundaryDiffeomorph_preservesOrientation (by decide)) β
  have hp : DifferentialForm.pullback F F.contMDiff β =
      DifferentialForm.pullback
        (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4))
        contMDiff_coe_sphere α := by
    dsimp only [β]
    rw [← DifferentialForm.pullback_comp]
    rfl
  rw [hp] at hchange
  exact hchange.trans (hStokes.symm.trans hbulk)

end IndexTheory
