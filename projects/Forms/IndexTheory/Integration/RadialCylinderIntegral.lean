import IndexTheory.Integration.CylinderStokes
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

/-- Pulling any smooth four-form through the actual radial contraction
cylinder gives its integral over the unit four-ball. The radial map collapses
the bottom face; its degeneracy there is handled by Stokes, not omitted. -/
theorem integralTopForm_radialCylinder_four
    (q : SmoothRiemannianMetric (𝓡 3) S3) (β : DifferentialForm (𝓡 4) E4 4) :
    let C := Topology.cylinderBoundaryAtlas (n := 3) (M := S3) (a := (0:ℝ)) (b := 1) zero_lt_one
    let _ := C.toChartedSpace
    let _ := C.isManifold
    let _ : CompactSpace ↥(univ ×ˢ Icc (0:ℝ) 1 : Set (S3 × ℝ)) :=
      isCompact_iff_compactSpace.mp (isCompact_univ.prod isCompact_Icc)
    let h : C^∞⟮𝓡∂ 4, ↥(univ ×ˢ Icc (0:ℝ) 1 : Set (S3 × ℝ)); 𝓡 4, E4⟯ :=
      ⟨fun p => p.val.2 • p.val.1.val,
        (contMDiff_snd.comp C.contMDiff_subtype_val).smul
          (contMDiff_coe_sphere.comp (contMDiff_fst.comp C.contMDiff_subtype_val))⟩
    integralTopForm (C.inducedMetric (q.prod (euclideanMetric (E := ℝ))))
      (C.orientation (timeFirstOrientation q (sphereOrientation 3 (by decide))))
      (DifferentialForm.pullback h h.contMDiff β) =
    integralTopFormOn euclideanMetric
      (ManifoldOrientation.modelSpace (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation (by simp))
      β (closedBall (0 : E4) 1) := by
  let C := Topology.cylinderBoundaryAtlas (n := 3) (M := S3) (a := (0:ℝ)) (b := 1) zero_lt_one
  let _ := C.toChartedSpace
  let _ := C.isManifold
  let K := ↥(univ ×ˢ Icc (0:ℝ) 1 : Set (S3 × ℝ))
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_univ.prod isCompact_Icc)
  let h : C^∞⟮𝓡∂ 4, K; 𝓡 4, E4⟯ := ⟨fun p => p.val.2 • p.val.1.val,
    (contMDiff_snd.comp C.contMDiff_subtype_val).smul
      (contMDiff_coe_sphere.comp (contMDiff_fst.comp C.contMDiff_subtype_val))⟩
  obtain ⟨α,hα⟩ := exists_primitive_topForm (n := 3) (by simp : finrank ℝ E4 = 3+1) β
  have hStokes := C.integralTopForm_pullback_sub_eq_of_cylinder zero_lt_one q
    (sphereOrientation 3 (by decide)) α h
  have hu : h ∘ C.cylinderSlice 1 ⟨zero_le_one,le_rfl⟩ = (Subtype.val : S3 → E4) := by
    funext x
    change (1:ℝ) • x.val = x.val
    exact one_smul ℝ x.val
  have hl : h ∘ C.cylinderSlice 0 ⟨le_rfl,zero_le_one⟩ = (fun _ : S3 => (0:E4)) := by
    funext x
    change (0:ℝ) • x.val = 0
    exact zero_smul ℝ x.val
  simp only [hu,hl,DifferentialForm.pullback_const,integralTopForm_zero,sub_zero,hα] at hStokes
  have hBall := integralTopFormOn_exteriorDerivative_unitBall q α
  rw [hα] at hBall
  exact hStokes.symm.trans hBall.symm

end IndexTheory
