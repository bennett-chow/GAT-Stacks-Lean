import IndexTheory.Topology.LinearSphereOrientation
import IndexTheory.Integration.TopFormChangeVariables
import IndexTheory.Integration.SphereRadialIntegral

/-! # The determinant-sign integral formula for normalized linear sphere maps -/
noncomputable section
open Set Metric Manifold Module
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.LocalDegree
namespace IndexTheory
variable {n : ℕ} [NeZero n]
private local instance : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (n+1))) = n+1) := ⟨by simp⟩

/-- A normalized invertible linear map acts on top-form integrals by its determinant sign. -/
theorem integralTopForm_linearSphereDiffeomorph
    (A : EuclideanSpace ℝ (Fin (n+1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (n+1)))
    (q : SmoothRiemannianMetric (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1))
    (α : DifferentialForm (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1) n) :
    integralTopForm q (sphereOrientation n (Nat.pos_of_ne_zero (NeZero.ne n)))
      (DifferentialForm.pullback (linearSphereDiffeomorph (n := n) (m := n) A)
        (linearSphereDiffeomorph (n := n) (m := n) A).contMDiff α) =
      (SignType.sign (LinearMap.det A.toLinearMap) : ℝ) *
        integralTopForm q (sphereOrientation n (Nat.pos_of_ne_zero (NeZero.ne n))) α := by
  have hA : LinearMap.det A.toLinearMap ≠ 0 := A.toLinearEquiv.isUnit_det'.ne_zero
  rcases hA.lt_or_gt with hneg | hpos
  · rw [sign_neg hneg, SignType.coe_neg_one, neg_one_mul]
    exact integralTopForm_pullback_of_reversesOrientation q q _ _ _
      (linearSphereDiffeomorph_preservesOrientation_opposite A _ hneg) α
  · rw [sign_pos hpos, SignType.coe_one, one_mul]
    exact integralTopForm_pullback q q _ _ _
      (linearSphereDiffeomorph_preservesOrientation A _ hpos) α

/-- The normalized radial form on S³ integrates under x ↦ Ax/‖Ax‖ to sign(det A).
This uses the actual diffeomorphism and orientation, without a degree-integral axiom. -/
theorem integral_normalizedLinearMap_radial_four
    (A : EuclideanSpace ℝ (Fin 4) ≃L[ℝ] EuclideanSpace ℝ (Fin 4))
    (q : SmoothRiemannianMetric (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    integralTopForm q (sphereOrientation 3 (by decide))
      (DifferentialForm.pullback (linearSphereDiffeomorph (n := 3) (m := 3) A)
        (linearSphereDiffeomorph (n := 3) (m := 3) A).contMDiff
        ((1 / (2 * Real.pi ^ 2)) • DifferentialForm.pullback
          (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4))
          contMDiff_coe_sphere
          (DifferentialForm.radial (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.continuousDet))) =
      (SignType.sign (LinearMap.det A.toLinearMap) : ℝ) := by
  rw [integralTopForm_linearSphereDiffeomorph, integralTopForm_smul,
    integralTopForm_radial_unitSphere_four]
  field_simp

end IndexTheory
