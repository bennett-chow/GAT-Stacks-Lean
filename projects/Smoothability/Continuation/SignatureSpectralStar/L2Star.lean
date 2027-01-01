import Continuation.SignatureExteriorEnergy.Integrated
import Continuation.SignatureAlternatingH1.Inclusion

/-! # Hodge star on the actual alternating L² completion -/
noncomputable section
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Integral.L2
open scoped Manifold ContDiff RealInnerProductSpace InnerProductSpace

namespace IndexTheory.Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]

private def smoothTensorStar (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) : SmoothCcTensor g 0 2 →ₗ[ℝ] SmoothCcTensor g 0 2 :=
  (smoothFormToTensor g).comp
    ((metricHodgeStarTwoForm g o).toLinearMap.comp (smoothTensorAlternatingForm g))

omit [T2Space M] in
private theorem smoothTensorStar_form (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) (α : DifferentialForm I M 2) :
    smoothTensorStar g o (smoothFormToTensor g α) =
      smoothFormToTensor g (metricHodgeStarTwoForm g o α) := by
  simp only [smoothTensorStar, LinearMap.comp_apply, LinearEquiv.coe_coe,
    smoothTensorAlternatingForm_smoothFormToTensor]

private theorem smoothTensorStar_twice (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) (S : SmoothCcTensor g 0 2) :
    smoothTensorStar g o (smoothTensorStar g o S) = smoothAlternatingProjection g 2 S := by
  change smoothTensorStar g o (smoothFormToTensor g
    (metricHodgeStarTwoForm g o (smoothTensorAlternatingForm g S))) = _
  rw [smoothTensorStar_form, metricHodgeStarTwoForm_apply_twice,
    smoothFormToTensor_smoothTensorAlternatingForm]

private theorem smoothTensorStar_norm (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) (S : SmoothCcTensor g 0 2) :
    ‖smoothTensorStar g o S‖ = ‖smoothAlternatingProjection g 2 S‖ := by
  have h := smoothFormToTensor_inner g
    (metricHodgeStarTwoForm g o (smoothTensorAlternatingForm g S))
    (metricHodgeStarTwoForm g o (smoothTensorAlternatingForm g S))
  rw [metricFormL2Inner_hodgeStarTwoForm, ← smoothFormToTensor_inner g,
    UniformSpace.Completion.inner_coe, UniformSpace.Completion.inner_coe] at h
  change ⟪smoothTensorStar g o S, smoothTensorStar g o S⟫_ℝ =
    ⟪smoothFormToTensor g (smoothTensorAlternatingForm g S),
      smoothFormToTensor g (smoothTensorAlternatingForm g S)⟫_ℝ at h
  rw [smoothFormToTensor_smoothTensorAlternatingForm,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

private def smoothTensorStarCLM (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) : SmoothCcTensor g 0 2 →L[ℝ] SmoothCcTensor g 0 2 :=
  (smoothTensorStar g o).mkContinuous 1 fun S => by
    rw [one_mul, smoothTensorStar_norm]
    have h := tensorL2AlternatingProjection_norm_le g 2 (S : TensorL2 0 2 g)
    simpa only [tensorL2AlternatingProjection_coe, UniformSpace.Completion.norm_coe] using h

private def tensorStar (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) : TensorL2 0 2 g →L[ℝ] TensorL2 0 2 g :=
  (smoothTensorStarCLM g o).completion

private theorem tensorStar_coe (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) (S : SmoothCcTensor g 0 2) :
    tensorStar g o (S : TensorL2 0 2 g) = (smoothTensorStar g o S : TensorL2 0 2 g) :=
  ContinuousLinearMap.completion_apply_coe (smoothTensorStarCLM g o) S

private theorem tensorStar_twice (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) (u : TensorL2 0 2 g) :
    tensorStar g o (tensorStar g o u) = tensorL2AlternatingProjection g 2 u := by
  induction u using UniformSpace.Completion.induction_on with
  | hp =>
    exact isClosed_eq ((tensorStar g o).continuous.comp (tensorStar g o).continuous)
      (tensorL2AlternatingProjection g 2).continuous
  | ih S => simp only [tensorStar_coe, smoothTensorStar_twice, tensorL2AlternatingProjection_coe]

private theorem tensorStar_norm (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) (u : TensorL2 0 2 g) :
    ‖tensorStar g o u‖ = ‖tensorL2AlternatingProjection g 2 u‖ := by
  induction u using UniformSpace.Completion.induction_on with
  | hp =>
    exact isClosed_eq (tensorStar g o).continuous.norm
      (tensorL2AlternatingProjection g 2).continuous.norm
  | ih S => simp only [tensorStar_coe, tensorL2AlternatingProjection_coe,
      UniformSpace.Completion.norm_coe, smoothTensorStar_norm]

private theorem tensorStar_projection (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) (u : TensorL2 0 2 g) :
    tensorL2AlternatingProjection g 2 (tensorStar g o u) = tensorStar g o u := by
  induction u using UniformSpace.Completion.induction_on with
  | hp =>
    exact isClosed_eq
      ((tensorL2AlternatingProjection g 2).continuous.comp (tensorStar g o).continuous)
      (tensorStar g o).continuous
  | ih S =>
    rw [tensorStar_coe, tensorL2AlternatingProjection_coe]
    change (smoothAlternatingProjection g 2 (smoothFormToTensor g
      (metricHodgeStarTwoForm g o (smoothTensorAlternatingForm g S))) : TensorL2 0 2 g) = _
    rw [smoothAlternatingProjection_smoothFormToTensor]
    rfl

private theorem projection_range (g : SmoothRiemannianMetric I M)
    (u : (tensorL2AlternatingProjection g 2).range) :
    tensorL2AlternatingProjection g 2 (u : TensorL2 0 2 g) = u := by
  obtain ⟨v, hv⟩ := u.property
  rw [← hv]
  exact tensorL2AlternatingProjection_idem g 2 v

/-- The metric Hodge star extends to an isometric involution of the actual L²
space of two-forms, with its existing tensor normalization. -/
def metricHodgeStarTwoFormL2 (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) :
    (tensorL2AlternatingProjection g 2).range ≃ₗᵢ[ℝ]
      (tensorL2AlternatingProjection g 2).range where
  toLinearEquiv :=
    { toFun := fun u => ⟨tensorStar g o u,
        ⟨tensorStar g o u, tensorStar_projection g o u⟩⟩
      invFun := fun u => ⟨tensorStar g o u,
        ⟨tensorStar g o u, tensorStar_projection g o u⟩⟩
      left_inv := fun u => Subtype.ext ((tensorStar_twice g o u).trans (projection_range g u))
      right_inv := fun u => Subtype.ext ((tensorStar_twice g o u).trans (projection_range g u))
      map_add' := fun u v => Subtype.ext
        (map_add (tensorStar g o) (u : TensorL2 0 2 g) (v : TensorL2 0 2 g))
      map_smul' := fun c u => Subtype.ext (map_smul (tensorStar g o) c (u : TensorL2 0 2 g)) }
  norm_map' := fun u => (tensorStar_norm g o u).trans (congrArg norm (projection_range g u))

/-- The completed star agrees with the geometric star on every smooth two-form. -/
@[simp] theorem metricHodgeStarTwoFormL2_smoothForm
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α : DifferentialForm I M 2) :
    metricHodgeStarTwoFormL2 g o (smoothFormToAlternatingL2 g 2 α) =
      smoothFormToAlternatingL2 g 2 (metricHodgeStarTwoForm g o α) := by
  apply Subtype.ext
  exact (tensorStar_coe g o (smoothFormToTensor g α)).trans
    (congrArg (fun S : SmoothCcTensor g 0 2 => (S : TensorL2 0 2 g))
      (smoothTensorStar_form g o α))

@[simp] theorem metricHodgeStarTwoFormL2_apply_twice
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (u : (tensorL2AlternatingProjection g 2).range) :
    metricHodgeStarTwoFormL2 g o (metricHodgeStarTwoFormL2 g o u) = u :=
  (metricHodgeStarTwoFormL2 g o).left_inv u

/-- On the completed L² space star is self-adjoint as well as isometric. -/
theorem metricHodgeStarTwoFormL2_isSelfAdjoint
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) :
    IsSelfAdjoint (metricHodgeStarTwoFormL2 g o).toContinuousLinearEquiv.toContinuousLinearMap := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro u v
  have h := (metricHodgeStarTwoFormL2 g o).inner_map_map u (metricHodgeStarTwoFormL2 g o v)
  rw [metricHodgeStarTwoFormL2_apply_twice] at h
  exact h

end IndexTheory.Analysis
