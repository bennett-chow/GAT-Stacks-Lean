import IndexTheory.Integration.CylinderStokes
import IndexTheory.Integration.PositiveDilation
import IndexTheory.Integration.RadialCylinderIntegral
import IndexTheory.Integration.UnitBallStokes
import IndexTheory.Tensor.TopFormPrimitive
import IndexTheory.Tensor.PullbackConstant
import IndexTheory.Topology.CylinderDomainAtlas

/-! # Radial cylinder integration without a polar-coordinate measure assumption -/
noncomputable section
open Set Metric Manifold Module Bundle
open scoped Manifold ContDiff Topology
open DifferentialGeometry
namespace IndexTheory
local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "S3" => sphere (0 : E4) 1
private local instance : Fact (finrank ℝ E4 = 3+1) := ⟨by simp⟩

/-- The actual radial contraction of a positive-radius ball transports the
four-form integral exactly, including its degenerate bottom face. -/
theorem integralTopForm_radialCylinder_radius_four
    {r : ℝ} (hr : 0 < r) (q : SmoothRiemannianMetric (𝓡 3) S3) (β : DifferentialForm (𝓡 4) E4 4) :
    let C := Topology.cylinderBoundaryAtlas (n := 3) (M := S3) (a := (0:ℝ)) (b := 1) zero_lt_one
    let _ := C.toChartedSpace
    let _ := C.isManifold
    let _ : CompactSpace ↥(univ ×ˢ Icc (0:ℝ) 1 : Set (S3 × ℝ)) :=
      isCompact_iff_compactSpace.mp (isCompact_univ.prod isCompact_Icc)
    let h : C^∞⟮𝓡∂ 4, ↥(univ ×ˢ Icc (0:ℝ) 1 : Set (S3 × ℝ)); 𝓡 4, E4⟯ :=
      ⟨fun p => (p.val.2 * r) • p.val.1.val,
        ((contMDiff_snd.comp C.contMDiff_subtype_val).mul contMDiff_const).smul
          (contMDiff_coe_sphere.comp (contMDiff_fst.comp C.contMDiff_subtype_val))⟩
    integralTopForm (C.inducedMetric (q.prod (euclideanMetric (E := ℝ))))
      (C.orientation (timeFirstOrientation q (sphereOrientation 3 (by decide))))
      (DifferentialForm.pullback h h.contMDiff β) =
    integralTopFormOn euclideanMetric
      (ManifoldOrientation.modelSpace (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation (by simp))
      β (closedBall (0 : E4) r) := by
  let C := Topology.cylinderBoundaryAtlas (n := 3) (M := S3) (a := (0:ℝ)) (b := 1) zero_lt_one
  let _ := C.toChartedSpace
  let _ := C.isManifold
  let K := ↥(univ ×ˢ Icc (0:ℝ) 1 : Set (S3 × ℝ))
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_univ.prod isCompact_Icc)
  let h : C^∞⟮𝓡∂ 4, K; 𝓡 4, E4⟯ := ⟨fun p => (p.val.2 * r) • p.val.1.val,
    ((contMDiff_snd.comp C.contMDiff_subtype_val).mul contMDiff_const).smul
      (contMDiff_coe_sphere.comp (contMDiff_fst.comp C.contMDiff_subtype_val))⟩
  let D := (LinearEquiv.smulOfNeZero ℝ E4 r hr.ne').toContinuousLinearEquiv.toDiffeomorph
  let h₁ : C^∞⟮𝓡∂ 4, K; 𝓡 4, E4⟯ := ⟨fun p => p.val.2 • p.val.1.val,
    (contMDiff_snd.comp C.contMDiff_subtype_val).smul
      (contMDiff_coe_sphere.comp (contMDiff_fst.comp C.contMDiff_subtype_val))⟩
  have he : D ∘ h₁ = h := by
    funext p
    change r • (p.val.2 • p.val.1.val) = (p.val.2 * r) • p.val.1.val
    rw [smul_smul, mul_comm]
  have hp : DifferentialForm.pullback h h.contMDiff β =
      DifferentialForm.pullback h₁ h₁.contMDiff
        (DifferentialForm.pullback D D.contMDiff β) := by
    simp only [← DifferentialForm.pullback_comp, he]
  change integralTopForm _ _ (DifferentialForm.pullback h h.contMDiff β) = _
  rw [hp]
  exact (integralTopForm_radialCylinder_four q
    (DifferentialForm.pullback D D.contMDiff β)).trans
      (integralTopFormOn_pullback_pos_smul_unitBall euclideanMetric euclideanMetric
        (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation (by simp) hr β)

end IndexTheory
