import IndexTheory.Analysis.TwoFormCurvatureGreen
import IndexTheory.Analysis.SmoothFormL2Pairing
import IndexTheory.Analysis.TwoFormCurvatureResolventRegularity

/-! # Smoothness of the actual two-form curvature Green operator -/
noncomputable section
open Bundle Manifold Module.End
open scoped Manifold ContDiff
open DifferentialGeometry

namespace IndexTheory.Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M]
variable (g : SmoothRiemannianMetric I M)

/-- The projection at the reciprocal curvature shift has a smooth form value
for every completed L² input. -/
theorem exists_smooth_twoFormCurvatureShiftedResolvent_projection
    (f : (tensorL2AlternatingProjection g 2).range) :
    ∃ α : DifferentialForm I M 2, smoothFormToAlternatingL2 g 2 α =
      (eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap
        (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)⁻¹).starProjection f := by
  apply exists_smooth_twoFormCurvatureShiftedResolvent_eigenvector g _
    (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)⁻¹
  exact mem_eigenspace_iff.mp (Submodule.starProjection_apply_mem _ f)

/-- Smooth forcing has a smooth representative under the actual weak curvature
Green operator. -/
theorem exists_smooth_twoFormCurvatureGreen (α : DifferentialForm I M 2) :
    ∃ β : DifferentialForm I M 2, smoothFormToAlternatingL2 g 2 β =
      twoFormCurvatureGreen g (smoothFormToAlternatingL2 g 2 α) := by
  obtain ⟨η, hη⟩ := exists_smooth_twoFormCurvatureShiftedResolvent_projection g
    (smoothFormToAlternatingL2 g 2 α)
  apply exists_smooth_of_twoFormCurvatureShiftedResolvent_eq g _ (α - η)
    (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)
  rw [map_sub, hη]
  exact congrArg (fun L => L (smoothFormToAlternatingL2 g 2 α))
    (twoFormCurvatureGreen_resolvent g)

private def liftToSmoothForms
    (L : DifferentialForm I M 2 →ₗ[ℝ] (tensorL2AlternatingProjection g 2).range)
    (hL : ∀ α, ∃ β, smoothFormToAlternatingL2 g 2 β = L α) :
    DifferentialForm I M 2 →ₗ[ℝ] DifferentialForm I M 2 :=
  (LinearEquiv.ofInjective (smoothFormToAlternatingL2 g 2)
    (smoothFormToAlternatingL2_injective g 2)).symm.toLinearMap.comp
      (L.codRestrict (smoothFormToAlternatingL2 g 2).range hL)

omit [I.Boundaryless] in
private theorem liftToSmoothForms_apply
    (L : DifferentialForm I M 2 →ₗ[ℝ] (tensorL2AlternatingProjection g 2).range)
    (hL : ∀ α, ∃ β, smoothFormToAlternatingL2 g 2 β = L α) (α : DifferentialForm I M 2) :
    smoothFormToAlternatingL2 g 2 (liftToSmoothForms g L hL α) = L α := by
  exact congrArg Subtype.val
    ((LinearEquiv.ofInjective (smoothFormToAlternatingL2 g 2)
      (smoothFormToAlternatingL2_injective g 2)).apply_symm_apply
        ⟨L α, hL α⟩)

/-- The actual curvature Green operator on smooth two-forms. -/
def smoothTwoFormCurvatureGreen : DifferentialForm I M 2 →ₗ[ℝ] DifferentialForm I M 2 :=
  liftToSmoothForms g
    ((twoFormCurvatureGreen g).toLinearMap.comp (smoothFormToAlternatingL2 g 2))
    (exists_smooth_twoFormCurvatureGreen g)

/-- The smooth Green map realizes the same completed Green operator. -/
theorem smoothTwoFormCurvatureGreen_toL2 (α : DifferentialForm I M 2) :
    smoothFormToAlternatingL2 g 2 (smoothTwoFormCurvatureGreen g α) =
      twoFormCurvatureGreen g (smoothFormToAlternatingL2 g 2 α) :=
  liftToSmoothForms_apply g _ _ α

/-- The kernel projection of the weak curvature operator on smooth two-forms. -/
def smoothTwoFormCurvatureKernelProjection :
    DifferentialForm I M 2 →ₗ[ℝ] DifferentialForm I M 2 :=
  liftToSmoothForms g
    ((eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap
      (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)⁻¹).starProjection.toLinearMap.comp
        (smoothFormToAlternatingL2 g 2))
    (fun α => exists_smooth_twoFormCurvatureShiftedResolvent_projection g
      (smoothFormToAlternatingL2 g 2 α))

/-- The smooth kernel projection realizes the canonical completed projection. -/
theorem smoothTwoFormCurvatureKernelProjection_toL2 (α : DifferentialForm I M 2) :
    smoothFormToAlternatingL2 g 2 (smoothTwoFormCurvatureKernelProjection g α) =
      (eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap
        (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)⁻¹).starProjection
        (smoothFormToAlternatingL2 g 2 α) :=
  liftToSmoothForms_apply g _ _ α

/-- The smooth kernel projection is idempotent. -/
theorem smoothTwoFormCurvatureKernelProjection_idem (α : DifferentialForm I M 2) :
    smoothTwoFormCurvatureKernelProjection g (smoothTwoFormCurvatureKernelProjection g α) =
      smoothTwoFormCurvatureKernelProjection g α := by
  apply smoothFormToAlternatingL2_injective g 2
  simp only [smoothTwoFormCurvatureKernelProjection_toL2]
  exact Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ _)

/-- The smooth Green operator vanishes on the kernel projection. -/
theorem smoothTwoFormCurvatureGreen_projection (α : DifferentialForm I M 2) :
    smoothTwoFormCurvatureGreen g (smoothTwoFormCurvatureKernelProjection g α) = 0 := by
  apply smoothFormToAlternatingL2_injective g 2
  rw [smoothTwoFormCurvatureGreen_toL2, smoothTwoFormCurvatureKernelProjection_toL2, map_zero]
  exact congrArg (fun L => L (smoothFormToAlternatingL2 g 2 α))
    (twoFormCurvatureGreen_projection_right g)

/-- Smooth Green values have zero kernel projection. -/
theorem smoothTwoFormCurvatureKernelProjection_green (α : DifferentialForm I M 2) :
    smoothTwoFormCurvatureKernelProjection g (smoothTwoFormCurvatureGreen g α) = 0 := by
  apply smoothFormToAlternatingL2_injective g 2
  rw [smoothTwoFormCurvatureKernelProjection_toL2, smoothTwoFormCurvatureGreen_toL2, map_zero]
  exact congrArg (fun L => L (smoothFormToAlternatingL2 g 2 α))
    (twoFormCurvatureGreen_projection_left g)

end IndexTheory.Analysis
