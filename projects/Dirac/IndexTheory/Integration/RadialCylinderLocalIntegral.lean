import IndexTheory.Integration.RadialCylinderRadiusIntegral
import IndexTheory.Integration.TopFormCompactIntegralExtension

/-! # Radial integration of a top form defined near a closed ball -/
noncomputable section
open Set Metric Manifold Module Bundle
open scoped Manifold ContDiff Topology
open DifferentialGeometry
namespace IndexTheory
local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "S3" => sphere (0 : E4) 1
private local instance : Fact (finrank ℝ E4 = 3+1) := ⟨by simp⟩

private theorem radialCylinder_mem_closedBall {r : ℝ} (hr : 0 < r)
    (p : ↥(univ ×ˢ Icc (0:ℝ) 1 : Set (S3 × ℝ))) :
    (p.val.2 * r) • p.val.1.val ∈ closedBall (0 : E4) r := by
  rw [mem_closedBall_zero_iff, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (mul_nonneg p.property.2.1 hr.le),
    mem_sphere_zero_iff_norm.mp p.val.1.property, mul_one]
  exact mul_le_of_le_one_left hr.le p.property.2.2

/-- The actual radial cylinder integrates any smooth four-form on a neighborhood
of the closed ball, using the restricted Euclidean metric and orientation.
No extension of the given form is part of the input. -/
theorem integralTopForm_radialCylinder_restrictOpen_four
    {r : ℝ} (hr : 0 < r) (q : SmoothRiemannianMetric (𝓡 3) S3)
    (U : TopologicalSpace.Opens E4) (hBU : closedBall (0 : E4) r ⊆ U)
    (β : DifferentialForm (𝓡 4) U 4) :
    let C := Topology.cylinderBoundaryAtlas (n := 3) (M := S3) (a := (0:ℝ)) (b := 1) zero_lt_one
    let _ := C.toChartedSpace
    let _ := C.isManifold
    let _ : CompactSpace ↥(univ ×ˢ Icc (0:ℝ) 1 : Set (S3 × ℝ)) :=
      isCompact_iff_compactSpace.mp (isCompact_univ.prod isCompact_Icc)
    let _ : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen (𝓡 4) U.isOpen)
    let h : C^∞⟮𝓡∂ 4, ↥(univ ×ˢ Icc (0:ℝ) 1 : Set (S3 × ℝ)); 𝓡 4, U⟯ :=
      ⟨fun p => ⟨(p.val.2 * r) • p.val.1.val, hBU (radialCylinder_mem_closedBall hr p)⟩,
        (ContMDiff.subtypeVal_comp_iff U _).mp
          (((contMDiff_snd.comp C.contMDiff_subtype_val).mul contMDiff_const).smul
            (contMDiff_coe_sphere.comp (contMDiff_fst.comp C.contMDiff_subtype_val)))⟩
    integralTopForm (C.inducedMetric (q.prod (euclideanMetric (E := ℝ))))
      (C.orientation (timeFirstOrientation q (sphereOrientation 3 (by decide))))
      (DifferentialForm.pullback h h.contMDiff β) =
    integralTopFormOn ((euclideanMetric (E := E4)).restrictOpen U)
      ((ManifoldOrientation.modelSpace
        (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation (by simp)).restrictOpen U)
      β ((Subtype.val : U → E4) ⁻¹' closedBall (0 : E4) r) := by
  let C := Topology.cylinderBoundaryAtlas (n := 3) (M := S3) (a := (0:ℝ)) (b := 1) zero_lt_one
  let _ := C.toChartedSpace
  let _ := C.isManifold
  let K := ↥(univ ×ˢ Icc (0:ℝ) 1 : Set (S3 × ℝ))
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_univ.prod isCompact_Icc)
  let _ : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen (𝓡 4) U.isOpen)
  let h : C^∞⟮𝓡∂ 4, K; 𝓡 4, U⟯ :=
    ⟨fun p => ⟨(p.val.2 * r) • p.val.1.val, hBU (radialCylinder_mem_closedBall hr p)⟩,
      (ContMDiff.subtypeVal_comp_iff U _).mp
        (((contMDiff_snd.comp C.contMDiff_subtype_val).mul contMDiff_const).smul
          (contMDiff_coe_sphere.comp (contMDiff_fst.comp C.contMDiff_subtype_val)))⟩
  let hE : C^∞⟮𝓡∂ 4, K; 𝓡 4, E4⟯ :=
    ⟨fun p => (p.val.2 * r) • p.val.1.val,
      ((contMDiff_snd.comp C.contMDiff_subtype_val).mul contMDiff_const).smul
        (contMDiff_coe_sphere.comp (contMDiff_fst.comp C.contMDiff_subtype_val))⟩
  obtain ⟨γ,_,⟨V,hBV,_,hpoint⟩,hintegral⟩ :=
    exists_compactSupport_integral_extension_on_isCompact euclideanMetric
      (ManifoldOrientation.modelSpace (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation
        (by simp)) U β (isCompact_closedBall 0 r) hBU
  have hp : DifferentialForm.pullback h h.contMDiff β =
      DifferentialForm.pullback hE hE.contMDiff γ := by
    have hp' : DifferentialForm.pullback h h.contMDiff β =
        DifferentialForm.pullback h h.contMDiff
          (DifferentialForm.pullback (Subtype.val : U → E4) contMDiff_subtype_val γ) := by
      apply ContMDiffSection.ext
      intro p
      rw [DifferentialForm.pullback_apply, DifferentialForm.pullback_apply,
        DifferentialForm.pullback_apply, mfderiv_subtype_val]
      rw [← hpoint (h p) (hBV (radialCylinder_mem_closedBall hr p))]
      rfl
    exact hp'.trans (DifferentialForm.pullback_comp h h.contMDiff
      (Subtype.val : U → E4) contMDiff_subtype_val γ).symm
  change integralTopForm _ _ (DifferentialForm.pullback h h.contMDiff β) = _
  rw [hp]
  exact (integralTopForm_radialCylinder_radius_four hr q γ).trans hintegral

end IndexTheory
