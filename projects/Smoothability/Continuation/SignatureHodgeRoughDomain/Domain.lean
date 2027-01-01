import Continuation.SignatureHodgeRealization.Realization
import Continuation.SignaturePotentialResolvent.NativeResolvent

/-! The alternating Hodge domain and the L² range of the mixed tensor rough resolvent. -/
noncomputable section
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Integral.L2
open scoped Manifold ContDiff RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M]
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral

/-- The original variational rough tensor solution followed by the original inclusion into L². -/
noncomputable def tensorResolventL2 (g : SmoothRiemannianMetric I M) (r s : ℕ) :
    TensorL2 r s g →L[ℝ] TensorL2 r s g :=
  (TensorH1ComplToTensorL2 (I := I) (M := M) g r s).comp
    (tensorResolvent (I := I) (M := M) g r s)

@[simp] lemma tensorResolventL2_apply (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (f : TensorL2 r s g) :
    tensorResolventL2 (I := I) (M := M) g r s f =
      TensorH1ComplToTensorL2 (I := I) (M := M) g r s
        (tensorResolvent (I := I) (M := M) g r s f) := rfl

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral

open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
namespace IndexTheory.Analysis

private theorem inner_projection_left
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    (P : X →L[ℝ] X) (hP : IsStarProjection P) (u : X) {v : X} (hv : v ∈ P.range) :
    ⟪P u, v⟫ = ⟪u, v⟫ := by
  obtain ⟨w, rfl⟩ := hv
  have hi : P (P w) = P w := congrArg (fun A : X →L[ℝ] X => A w) hP.isIdempotentElem
  simpa only [ContinuousLinearMap.coe_coe, hi] using hP.isSelfAdjoint.isSymmetric u (P w)

private theorem mem_curvature_range_of_mem_rough_range
    (g : SmoothRiemannianMetric I M) (u : (tensorL2AlternatingProjection g 2).range)
    (hu : (u : TensorL2 0 2 g) ∈ (tensorResolventL2 g 0 2).range) :
    u ∈ (twoFormCurvatureShiftedResolvent g).range := by
  obtain ⟨z, hz⟩ := hu
  change tensorResolventL2 g 0 2 z = (u : TensorL2 0 2 g) at hz
  let v := (tensorH1AlternatingProjection g 2).rangeRestrict (tensorResolvent g 0 2 z)
  have hjv : alternatingTensorInclusion g 2 v = u := by
    apply Subtype.ext
    change TensorH1ComplToTensorL2 g 0 2
      (tensorH1AlternatingProjection g 2 (tensorResolvent g 0 2 z)) = u
    have hc := congrArg (fun L : TensorH1Compl g 0 2 →L[ℝ] TensorL2 0 2 g =>
      L (tensorResolvent g 0 2 z)) (tensorAlternatingProjection_inclusion g 2)
    change TensorH1ComplToTensorL2 g 0 2
      (tensorH1AlternatingProjection g 2 (tensorResolvent g 0 2 z)) =
      tensorL2AlternatingProjection g 2 (tensorResolventL2 g 0 2 z) at hc
    rw [hc, hz]
    obtain ⟨w, hw⟩ := u.property
    rw [← hw]
    exact tensorL2AlternatingProjection_idem g 2 w
  let f := (tensorL2AlternatingProjection g 2).rangeRestrict
    (z + tensorL2TwoFormCurvaturePotential g u +
      ‖alternatingL2TwoFormCurvaturePotential g‖ • (u : TensorL2 0 2 g))
  have hv : v = twoFormCurvatureShiftedSolution g f := by
    apply twoFormCurvatureShiftedSolution_unique
    intro w
    rw [hjv]
    change ⟪tensorH1AlternatingProjection g 2 (tensorResolvent g 0 2 z),
        (w : TensorH1Compl g 0 2)⟫ +
      ⟪tensorL2TwoFormCurvaturePotential g u,
        (alternatingTensorInclusion g 2 w : TensorL2 0 2 g)⟫ +
      ‖alternatingL2TwoFormCurvaturePotential g‖ *
        ⟪(u : TensorL2 0 2 g), (alternatingTensorInclusion g 2 w : TensorL2 0 2 g)⟫ =
      ⟪tensorL2AlternatingProjection g 2
        (z + tensorL2TwoFormCurvaturePotential g u +
          ‖alternatingL2TwoFormCurvaturePotential g‖ • (u : TensorL2 0 2 g)),
        (alternatingTensorInclusion g 2 w : TensorL2 0 2 g)⟫
    rw [inner_projection_left _ (tensorH1AlternatingProjection_isStarProjection g 2)
      _ w.property, tensorResolvent_inner_eq_lpFunctional,
      inner_projection_left _ (tensorL2AlternatingProjection_isStarProjection g 2)
        _ (alternatingTensorInclusion g 2 w).property,
      inner_add_left, inner_add_left, real_inner_smul_left]
    have hcomm : ⟪TensorH1ComplToTensorL2 g 0 2 w, z⟫ =
        ⟪z, (alternatingTensorInclusion g 2 w : TensorL2 0 2 g)⟫ := real_inner_comm _ _
    rw [hcomm]
  exact ⟨f, (congrArg (alternatingTensorInclusion g 2) hv).symm.trans hjv⟩

/-- The Hodge operator domain is precisely the alternating part of the actual
rough tensor resolvent range. -/
theorem hodgeLaplacianTwoFormL2_domain_eq_roughResolventRange
    (g : SmoothRiemannianMetric I M) :
    (hodgeLaplacianTwoFormL2 g).domain =
      (tensorResolventL2 g 0 2).range.comap
        (tensorL2AlternatingProjection g 2).range.subtype := by
  rw [hodgeLaplacianTwoFormL2_domain]
  ext u
  constructor
  · rintro ⟨f, rfl⟩
    refine ⟨(f : TensorL2 0 2 g) - tensorL2TwoFormCurvaturePotential g
      (twoFormCurvatureShiftedResolvent g f) -
        ‖alternatingL2TwoFormCurvaturePotential g‖ •
          (twoFormCurvatureShiftedResolvent g f : TensorL2 0 2 g), ?_⟩
    exact (congrArg (TensorH1ComplToTensorL2 g 0 2)
      (twoFormCurvatureShiftedSolution_eq_tensorResolvent g f)).symm
  · exact mem_curvature_range_of_mem_rough_range g u

end IndexTheory.Analysis
