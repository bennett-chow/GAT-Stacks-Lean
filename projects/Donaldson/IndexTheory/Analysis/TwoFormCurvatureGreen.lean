import IndexTheory.Analysis.TwoFormCurvatureCompactResolvent
import IndexTheory.Analysis.CompactSelfAdjointReducedResolvent

/-! # Green operator for the weak two-form curvature operator

The reduced resolvent at the reciprocal of the canonical shift gives the
bounded Green operator. Its variational identity is tied to the actual
alternating H¹ and L² spaces; the differential Hodge identification is separate.
-/
noncomputable section
open Bundle Manifold Module.End
open scoped Manifold ContDiff RealInnerProductSpace
open DifferentialGeometry

namespace IndexTheory.Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M]
variable (g : SmoothRiemannianMetric I M)

omit [I.Boundaryless] in
private theorem curvatureShift_ne_zero : ‖alternatingL2TwoFormCurvaturePotential g‖ + 1 ≠ 0 := by
  positivity

private def curvatureReducedResolvent :=
  compactSelfAdjointReducedResolvent (twoFormCurvatureShiftedResolvent g)
    (twoFormCurvatureShiftedResolvent_isCompactOperator g)
    (twoFormCurvatureShiftedResolvent_isSelfAdjoint g)
    (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)⁻¹
    (inv_ne_zero (curvatureShift_ne_zero g))

private theorem curvatureReducedResolvent_commute :
    Commute (twoFormCurvatureShiftedResolvent g) (curvatureReducedResolvent g) := by
  have hl := compactSelfAdjointReducedResolvent_left
    (twoFormCurvatureShiftedResolvent g) (twoFormCurvatureShiftedResolvent_isCompactOperator g)
    (twoFormCurvatureShiftedResolvent_isSelfAdjoint g) _
    (inv_ne_zero (curvatureShift_ne_zero g))
  have hr := compactSelfAdjointReducedResolvent_right
    (twoFormCurvatureShiftedResolvent g) (twoFormCurvatureShiftedResolvent_isCompactOperator g)
    (twoFormCurvatureShiftedResolvent_isSelfAdjoint g) _
    (inv_ne_zero (curvatureShift_ne_zero g))
  apply ContinuousLinearMap.ext
  intro x
  have h := congrArg (fun L => L x) (hl.trans hr.symm)
  change (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)⁻¹ •
      curvatureReducedResolvent g x -
      twoFormCurvatureShiftedResolvent g (curvatureReducedResolvent g x) =
    curvatureReducedResolvent g
      ((‖alternatingL2TwoFormCurvaturePotential g‖ + 1)⁻¹ • x -
        twoFormCurvatureShiftedResolvent g x) at h
  rw [map_sub, map_smul] at h
  exact sub_right_inj.mp h

/-- The Green operator of the actual weak connection-plus-curvature operator. -/
def twoFormCurvatureGreen :
    (tensorL2AlternatingProjection g 2).range →L[ℝ]
      (tensorL2AlternatingProjection g 2).range :=
  (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)⁻¹ •
    (twoFormCurvatureShiftedResolvent g ∘L curvatureReducedResolvent g)

/-- The Green operator is self-adjoint. -/
theorem twoFormCurvatureGreen_isSelfAdjoint : IsSelfAdjoint (twoFormCurvatureGreen g) := by
  have hR := twoFormCurvatureShiftedResolvent_isSelfAdjoint g
  have hS := compactSelfAdjointReducedResolvent_isSelfAdjoint
    (twoFormCurvatureShiftedResolvent g) (twoFormCurvatureShiftedResolvent_isCompactOperator g)
    hR _ (inv_ne_zero (curvatureShift_ne_zero g))
  apply LinearMap.IsSymmetric.isSelfAdjoint
  intro x y
  change inner ℝ ((‖alternatingL2TwoFormCurvaturePotential g‖ + 1)⁻¹ •
      twoFormCurvatureShiftedResolvent g (curvatureReducedResolvent g x)) y =
    inner ℝ x ((‖alternatingL2TwoFormCurvaturePotential g‖ + 1)⁻¹ •
      twoFormCurvatureShiftedResolvent g (curvatureReducedResolvent g y))
  rw [real_inner_smul_left
    (twoFormCurvatureShiftedResolvent g (curvatureReducedResolvent g x)) y
    (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)⁻¹,
    real_inner_smul_right x
      (twoFormCurvatureShiftedResolvent g (curvatureReducedResolvent g y))
      (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)⁻¹]
  have hr : inner ℝ (twoFormCurvatureShiftedResolvent g (curvatureReducedResolvent g x)) y =
      inner ℝ (curvatureReducedResolvent g x) (twoFormCurvatureShiftedResolvent g y) :=
    hR.isSymmetric (curvatureReducedResolvent g x) y
  have hs' : inner ℝ (curvatureReducedResolvent g x) (twoFormCurvatureShiftedResolvent g y) =
      inner ℝ x (curvatureReducedResolvent g (twoFormCurvatureShiftedResolvent g y)) :=
    hS.isSymmetric x (twoFormCurvatureShiftedResolvent g y)
  have hc' : twoFormCurvatureShiftedResolvent g (curvatureReducedResolvent g y) =
      curvatureReducedResolvent g (twoFormCurvatureShiftedResolvent g y) :=
    congrArg (fun L => L y) (curvatureReducedResolvent_commute g).eq
  rw [hr, hs', hc']

/-- The Green operator is the actual shifted resolvent of its affine right side. -/
theorem twoFormCurvatureGreen_resolvent :
    twoFormCurvatureGreen g = twoFormCurvatureShiftedResolvent g ∘L
      (1 - (eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap
        (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)⁻¹).starProjection +
        (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) • twoFormCurvatureGreen g) := by
  have hl := compactSelfAdjointReducedResolvent_left
    (twoFormCurvatureShiftedResolvent g) (twoFormCurvatureShiftedResolvent_isCompactOperator g)
    (twoFormCurvatureShiftedResolvent_isSelfAdjoint g) _
    (inv_ne_zero (curvatureShift_ne_zero g))
  apply ContinuousLinearMap.ext
  intro x
  have h := congrArg (fun L => L x) hl
  change (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)⁻¹ • curvatureReducedResolvent g x -
      twoFormCurvatureShiftedResolvent g (curvatureReducedResolvent g x) =
    x - (eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap
      (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)⁻¹).starProjection x at h
  change (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)⁻¹ •
      twoFormCurvatureShiftedResolvent g (curvatureReducedResolvent g x) =
    twoFormCurvatureShiftedResolvent g ((x -
      (eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap
        (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)⁻¹).starProjection x) +
      (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) •
        ((‖alternatingL2TwoFormCurvaturePotential g‖ + 1)⁻¹ •
          twoFormCurvatureShiftedResolvent g (curvatureReducedResolvent g x)))
  rw [smul_smul, mul_inv_cancel₀ (curvatureShift_ne_zero g), one_smul, ← h,
    sub_add_cancel, map_smul]

/-- The Green operator takes values orthogonal to the zero eigenspace of the weak operator. -/
theorem twoFormCurvatureGreen_projection_left :
    (eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap
      (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)⁻¹).starProjection ∘L
      twoFormCurvatureGreen g = 0 := by
  have hp := compactSelfAdjointReducedResolvent_projection_left
    (twoFormCurvatureShiftedResolvent g) (twoFormCurvatureShiftedResolvent_isCompactOperator g)
    (twoFormCurvatureShiftedResolvent_isSelfAdjoint g) _
    (inv_ne_zero (curvatureShift_ne_zero g))
  apply ContinuousLinearMap.ext
  intro x
  have hp' := congrArg (fun L => L (twoFormCurvatureShiftedResolvent g x)) hp
  change (eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap
      (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)⁻¹).starProjection
    (curvatureReducedResolvent g (twoFormCurvatureShiftedResolvent g x)) = 0 at hp'
  change (eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap
      (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)⁻¹).starProjection
    ((‖alternatingL2TwoFormCurvaturePotential g‖ + 1)⁻¹ •
      twoFormCurvatureShiftedResolvent g (curvatureReducedResolvent g x)) = 0
  have hc' : twoFormCurvatureShiftedResolvent g (curvatureReducedResolvent g x) =
      curvatureReducedResolvent g (twoFormCurvatureShiftedResolvent g x) :=
    congrArg (fun L => L x) (curvatureReducedResolvent_commute g).eq
  rw [map_smul, hc', hp', smul_zero]

/-- The Green operator vanishes on the zero eigenspace of the weak operator. -/
theorem twoFormCurvatureGreen_projection_right :
    twoFormCurvatureGreen g ∘L
      (eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap
        (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)⁻¹).starProjection = 0 := by
  have hp := compactSelfAdjointReducedResolvent_projection_right
    (twoFormCurvatureShiftedResolvent g) (twoFormCurvatureShiftedResolvent_isCompactOperator g)
    (twoFormCurvatureShiftedResolvent_isSelfAdjoint g) _
    (inv_ne_zero (curvatureShift_ne_zero g))
  apply ContinuousLinearMap.ext
  intro x
  have hp' := congrArg (fun L => L x) hp
  change curvatureReducedResolvent g
    ((eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap
      (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)⁻¹).starProjection x) = 0 at hp'
  change (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)⁻¹ •
    twoFormCurvatureShiftedResolvent g (curvatureReducedResolvent g
      ((eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap
        (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)⁻¹).starProjection x)) = 0
  rw [hp', map_zero, smul_zero]

/-- The Green operator with values in the actual alternating energy space. -/
def twoFormCurvatureGreenSolution :
    (tensorL2AlternatingProjection g 2).range →L[ℝ]
      (tensorH1AlternatingProjection g 2).range :=
  twoFormCurvatureShiftedSolution g ∘L
    (1 - (eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap
      (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)⁻¹).starProjection +
      (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) • twoFormCurvatureGreen g)

/-- The energy solution realizes the bounded L² Green operator. -/
theorem twoFormCurvatureGreenSolution_inclusion :
    alternatingTensorInclusion g 2 ∘L twoFormCurvatureGreenSolution g =
      twoFormCurvatureGreen g := by
  rw [twoFormCurvatureGreen_resolvent g]
  rfl

/-- The unshifted variational Green identity against every alternating energy test. -/
theorem twoFormCurvatureGreenSolution_spec
    (f : (tensorL2AlternatingProjection g 2).range)
    (v : (tensorH1AlternatingProjection g 2).range) :
    let u := twoFormCurvatureGreenSolution g f
    ⟪u, v⟫ + ⟪alternatingL2TwoFormCurvaturePotential g
      (alternatingTensorInclusion g 2 u), alternatingTensorInclusion g 2 v⟫ -
      ⟪alternatingTensorInclusion g 2 u, alternatingTensorInclusion g 2 v⟫ =
    ⟪f - (eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap
      (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)⁻¹).starProjection f,
      alternatingTensorInclusion g 2 v⟫ := by
  have h := twoFormCurvatureShiftedSolution_spec g
    (f - (eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap
      (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)⁻¹).starProjection f +
      (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) • twoFormCurvatureGreen g f) v
  change ⟪twoFormCurvatureGreenSolution g f, v⟫ +
    ⟪alternatingL2TwoFormCurvaturePotential g
      (alternatingTensorInclusion g 2 (twoFormCurvatureGreenSolution g f)),
      alternatingTensorInclusion g 2 v⟫ +
    ‖alternatingL2TwoFormCurvaturePotential g‖ *
      ⟪alternatingTensorInclusion g 2 (twoFormCurvatureGreenSolution g f),
        alternatingTensorInclusion g 2 v⟫ = _ at h
  have hu := congrArg (fun L => L f) (twoFormCurvatureGreenSolution_inclusion g)
  simp only [ContinuousLinearMap.comp_apply] at hu
  rw [inner_add_left, real_inner_smul_left (twoFormCurvatureGreen g f)
    (alternatingTensorInclusion g 2 v) (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)] at h
  dsimp only
  rw [hu] at h ⊢
  linarith

end IndexTheory.Analysis
