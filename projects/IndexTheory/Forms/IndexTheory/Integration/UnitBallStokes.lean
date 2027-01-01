import IndexTheory.Topology.BallBoundaryOrientation
import IndexTheory.Integration.SmoothDomainStokes
import IndexTheory.Integration.TopFormChangeVariables

/-! # Stokes with the standard sphere as the actual ball boundary -/
noncomputable section
open Set Metric Manifold Module Bundle
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry.Boundary
open DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary
namespace IndexTheory
variable {n : ℕ} [NeZero n]
private local instance : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (n+1))) = n+1) := ⟨by simp⟩

/-- Stokes on the actual unit ball, with the standard outward sphere
orientation and any auxiliary metric on its boundary. -/
theorem integralTopFormOn_exteriorDerivative_unitBall
    (q : SmoothRiemannianMetric (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1))
    (α : DifferentialForm (𝓡 (n+1)) (EuclideanSpace ℝ (Fin (n+1))) n) :
    integralTopFormOn euclideanMetric
      (ManifoldOrientation.modelSpace (EuclideanSpace.basisFun (Fin (n+1)) ℝ).toBasis.orientation (by simp))
      (DifferentialForm.exteriorDerivative α) (closedBall (0 : EuclideanSpace ℝ (Fin (n+1))) 1) =
    integralTopForm q (sphereOrientation n (Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)))
      (DifferentialForm.pullback
        (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1 → EuclideanSpace ℝ (Fin (n+1)))
        contMDiff_coe_sphere α) := by
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  let K := closedBall (0 : EuclideanSpace ℝ (Fin (n+1))) 1
  let C := unitClosedBallAtlas n
  let _ := C.toChartedSpace
  let _ := C.isManifold
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let o := ManifoldOrientation.modelSpace
    (EuclideanSpace.basisFun (Fin (n+1)) ℝ).toBasis.orientation (by simp)
  let F := C.closedBallBoundaryDiffeomorph
  let β := DifferentialForm.pullback
    ((Subtype.val : K → EuclideanSpace ℝ (Fin (n+1))) ∘ boundaryInclusion (𝓡∂ (n+1)) K)
    (C.contMDiff_subtype_val.comp boundaryInclusion_contMDiff) α
  have hStokes := C.integralTopFormOn_exteriorDerivative_eq_boundary
    (isCompact_closedBall _ _) euclideanMetric o α
  have hchange := integralTopForm_pullback q (inducedMetric (C.inducedMetric euclideanMetric))
    F (sphereOrientation n (Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)))
    (boundaryOrientation (C.inducedMetric euclideanMetric) (C.orientation o))
    (C.closedBallBoundaryDiffeomorph_preservesOrientation hn) β
  have hp : DifferentialForm.pullback F F.contMDiff β =
      DifferentialForm.pullback
        (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1 → EuclideanSpace ℝ (Fin (n+1)))
        contMDiff_coe_sphere α := by
    dsimp only [β]
    rw [← DifferentialForm.pullback_comp]
    rfl
  rw [hp] at hchange
  exact hStokes.trans hchange.symm

end IndexTheory
