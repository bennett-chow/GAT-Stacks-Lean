import IndexTheory.Analysis.AlternatingPotentialRegularity
import IndexTheory.Analysis.AlternatingSobolevCompactInclusion
import IndexTheory.Analysis.SmoothFormL2Pairing
import IndexTheory.Analysis.ShiftedPotentialGreen

/-! # Smooth Green operators for alternating tensor potentials in every degree

The affine regularity theorem supplies actual smooth representatives. Faithful
L² realization makes the smooth projection and Green maps canonical and linear.
The particular Hodge curvature field and differential identity are supplied by
the separate geometric bridge.
-/
noncomputable section
open Bundle Manifold Module.End
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Geometry.Connection

namespace IndexTheory.Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M]
variable (g : SmoothRiemannianMetric I M) (k : ℕ)
variable (Q : HomTensorRSField (E := E) (M := M) 0 k k I)
  (W : (tensorL2AlternatingProjection g k).range →L[ℝ]
    (tensorL2AlternatingProjection g k).range)
  (hQ : ∀ w : (tensorL2AlternatingProjection g k).range,
    homTensorRSFieldL2 g k k Q (w : TensorL2 0 k g) = (W w : TensorL2 0 k g))
  {c : ℝ} (hc : ‖W‖ + 1 ≤ c) (hW : W.toLinearMap.IsSymmetric)

include Q hQ in
/-- Projection onto the reciprocal-shift eigenspace is smoothing on every L² input. -/
theorem exists_smooth_alternatingPotential_projection
    (f : (tensorL2AlternatingProjection g k).range) :
    ∃ α : DifferentialForm I M k, smoothFormToAlternatingL2 g k α =
      (eigenspace (shiftedPotentialResolvent (alternatingTensorInclusion g k) W hc).toLinearMap
        c⁻¹).starProjection f := by
  have hcn : c ≠ 0 := by have := norm_nonneg W; linarith
  apply exists_smooth_of_alternatingPotentialResolvent_eq g k Q W hQ hc _ 0 c
  rw [map_zero, zero_add, map_smul]
  have he : shiftedPotentialResolvent (alternatingTensorInclusion g k) W hc
      ((eigenspace (shiftedPotentialResolvent (alternatingTensorInclusion g k) W hc).toLinearMap
        c⁻¹).starProjection f) = c⁻¹ •
      (eigenspace (shiftedPotentialResolvent (alternatingTensorInclusion g k) W hc).toLinearMap
        c⁻¹).starProjection f :=
    mem_eigenspace_iff.mp (Submodule.starProjection_apply_mem
      (eigenspace (shiftedPotentialResolvent (alternatingTensorInclusion g k) W hc).toLinearMap c⁻¹) f)
  rw [he, smul_smul, mul_inv_cancel₀ hcn, one_smul]

include Q hQ in
/-- Smooth forcing has a smooth Green value for the actual alternating potential. -/
theorem exists_smooth_alternatingPotentialGreen (α : DifferentialForm I M k) :
    ∃ β : DifferentialForm I M k, smoothFormToAlternatingL2 g k β =
      shiftedPotentialGreen (alternatingTensorInclusion g k)
        (alternatingTensorInclusion_isCompactOperator g k) W hW hc
        (smoothFormToAlternatingL2 g k α) := by
  obtain ⟨η, hη⟩ := exists_smooth_alternatingPotential_projection g k Q W hQ hc
    (smoothFormToAlternatingL2 g k α)
  apply exists_smooth_of_alternatingPotentialResolvent_eq g k Q W hQ hc _ (α - η) c
  rw [map_sub, hη]
  exact congrArg (fun L => L (smoothFormToAlternatingL2 g k α))
    (shiftedPotentialGreen_resolvent (alternatingTensorInclusion g k)
      (alternatingTensorInclusion_isCompactOperator g k) W hW hc)

private def liftToSmoothForms
    (L : DifferentialForm I M k →ₗ[ℝ] (tensorL2AlternatingProjection g k).range)
    (hL : ∀ α, ∃ β, smoothFormToAlternatingL2 g k β = L α) :
    DifferentialForm I M k →ₗ[ℝ] DifferentialForm I M k :=
  (LinearEquiv.ofInjective (smoothFormToAlternatingL2 g k)
    (smoothFormToAlternatingL2_injective g k)).symm.toLinearMap.comp
      (L.codRestrict (smoothFormToAlternatingL2 g k).range hL)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private theorem liftToSmoothForms_apply
    (L : DifferentialForm I M k →ₗ[ℝ] (tensorL2AlternatingProjection g k).range)
    (hL : ∀ α, ∃ β, smoothFormToAlternatingL2 g k β = L α) (α : DifferentialForm I M k) :
    smoothFormToAlternatingL2 g k (liftToSmoothForms g k L hL α) = L α := by
  exact congrArg Subtype.val
    ((LinearEquiv.ofInjective (smoothFormToAlternatingL2 g k)
      (smoothFormToAlternatingL2_injective g k)).apply_symm_apply
        ⟨L α, hL α⟩)

/-- The actual weak potential Green operator on smooth differential forms. -/
def smoothAlternatingPotentialGreen : DifferentialForm I M k →ₗ[ℝ] DifferentialForm I M k :=
  liftToSmoothForms g k
    ((shiftedPotentialGreen (alternatingTensorInclusion g k)
      (alternatingTensorInclusion_isCompactOperator g k) W hW hc).toLinearMap.comp (smoothFormToAlternatingL2 g k))
    (exists_smooth_alternatingPotentialGreen g k Q W hQ hc hW)

/-- The smooth Green map realizes the same completed Green operator. -/
theorem smoothAlternatingPotentialGreen_toL2 (α : DifferentialForm I M k) :
    smoothFormToAlternatingL2 g k (smoothAlternatingPotentialGreen g k Q W hQ hc hW α) =
      shiftedPotentialGreen (alternatingTensorInclusion g k)
      (alternatingTensorInclusion_isCompactOperator g k) W hW hc (smoothFormToAlternatingL2 g k α) :=
  liftToSmoothForms_apply g k _ _ α

/-- The kernel projection of the weak energy-plus-potential operator on smooth differential forms. -/
def smoothAlternatingPotentialProjection :
    DifferentialForm I M k →ₗ[ℝ] DifferentialForm I M k :=
  liftToSmoothForms g k
    ((eigenspace (shiftedPotentialResolvent (alternatingTensorInclusion g k) W hc).toLinearMap
      (c)⁻¹).starProjection.toLinearMap.comp
        (smoothFormToAlternatingL2 g k))
    (fun α => exists_smooth_alternatingPotential_projection g k Q W hQ hc
      (smoothFormToAlternatingL2 g k α))

/-- The smooth kernel projection realizes the canonical completed projection. -/
theorem smoothAlternatingPotentialProjection_toL2 (α : DifferentialForm I M k) :
    smoothFormToAlternatingL2 g k (smoothAlternatingPotentialProjection g k Q W hQ hc α) =
      (eigenspace (shiftedPotentialResolvent (alternatingTensorInclusion g k) W hc).toLinearMap
        (c)⁻¹).starProjection
        (smoothFormToAlternatingL2 g k α) :=
  liftToSmoothForms_apply g k _ _ α

/-- The smooth kernel projection is idempotent. -/
theorem smoothAlternatingPotentialProjection_idem (α : DifferentialForm I M k) :
    smoothAlternatingPotentialProjection g k Q W hQ hc (smoothAlternatingPotentialProjection g k Q W hQ hc α) =
      smoothAlternatingPotentialProjection g k Q W hQ hc α := by
  apply smoothFormToAlternatingL2_injective g k
  simp only [smoothAlternatingPotentialProjection_toL2]
  exact Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ _)

/-- The smooth Green operator vanishes on the kernel projection. -/
theorem smoothAlternatingPotentialGreen_projection (α : DifferentialForm I M k) :
    smoothAlternatingPotentialGreen g k Q W hQ hc hW (smoothAlternatingPotentialProjection g k Q W hQ hc α) = 0 := by
  apply smoothFormToAlternatingL2_injective g k
  rw [smoothAlternatingPotentialGreen_toL2, smoothAlternatingPotentialProjection_toL2, map_zero]
  exact congrArg (fun L => L (smoothFormToAlternatingL2 g k α))
    (shiftedPotentialGreen_projection_right (alternatingTensorInclusion g k)
      (alternatingTensorInclusion_isCompactOperator g k) W hW hc)

/-- Smooth Green values have zero kernel projection. -/
theorem smoothAlternatingPotentialProjection_green (α : DifferentialForm I M k) :
    smoothAlternatingPotentialProjection g k Q W hQ hc (smoothAlternatingPotentialGreen g k Q W hQ hc hW α) = 0 := by
  apply smoothFormToAlternatingL2_injective g k
  rw [smoothAlternatingPotentialProjection_toL2, smoothAlternatingPotentialGreen_toL2, map_zero]
  exact congrArg (fun L => L (smoothFormToAlternatingL2 g k α))
    (shiftedPotentialGreen_projection_left (alternatingTensorInclusion g k)
      (alternatingTensorInclusion_isCompactOperator g k) W hW hc)

end IndexTheory.Analysis
