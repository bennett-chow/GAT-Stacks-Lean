import IndexTheory.Analysis.HodgeLaplacianTwoFormL2
import IndexTheory.Analysis.TensorResolventSobolev
import IndexTheory.Analysis.TensorResolventH2

/-! # The spectral Sobolev domain of the two-form Hodge operator

The actual operator domain is the alternating part of the rough resolvent range,
and hence of spectral H². This identifies completed spaces and does not assert
chart Sobolev regularity or smoothness.
-/
noncomputable section
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open scoped Manifold ContDiff RealInnerProductSpace

namespace IndexTheory.Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M]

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

variable [NeZero (Module.finrank ℝ E)]

private theorem fractionalPower_toL2_of_order
    (g : SmoothRiemannianMetric I M) {σ τ : ℝ} (hσ : 0 ≤ σ) (hτ : 0 ≤ τ)
    (horder : τ = σ + 2) (v : TensorHs g 0 2 σ) :
    tensorHsToL2 (tensorResolventL2_isCompactOperator g 0 2) hτ
        (tensorHsEquivOfFractionalPower σ τ v) =
      tensorResolventL2 g 0 2
        (tensorHsToL2 (tensorResolventL2_isCompactOperator g 0 2) hσ v) := by
  subst τ
  exact tensorHsEquivOfFractionalPower_addTwo_toL2_apply g 0 2 hσ v

/-- Spectral H² is the exact domain of the actual Hodge operator after restriction
to alternating L² tensors. -/
theorem hodgeLaplacianTwoFormL2_domain_eq_spectralH2
    (g : SmoothRiemannianMetric I M) :
    (hodgeLaplacianTwoFormL2 g).domain =
      (tensorHsToL2 (tensorResolventL2_isCompactOperator g 0 2)
        (by norm_num : (0 : ℝ) ≤ 2)).range.comap
          (tensorL2AlternatingProjection g 2).range.subtype := by
  rw [hodgeLaplacianTwoFormL2_domain_eq_roughResolventRange]
  congr 1
  ext u
  constructor
  · rintro ⟨f, rfl⟩
    exact ⟨tensorResolventToH2 g 0 2 f, tensorResolventToH2_toL2_apply g 0 2 f⟩
  · rintro ⟨f, rfl⟩
    let z := (tensorHsEquivOfFractionalPower (g := g) (r := 0) (s := 2) 0 2).symm f
    refine ⟨tensorHsToL2 (tensorResolventL2_isCompactOperator g 0 2) (by norm_num) z, ?_⟩
    have h := fractionalPower_toL2_of_order g (σ := 0) (τ := 2)
      (by norm_num) (by norm_num) (by norm_num) z
    dsimp only [z] at h
    rw [LinearIsometryEquiv.apply_symm_apply] at h
    exact h.symm

/-- The completed Hodge operator controls the spectral H² norm with a constant
produced from its actual bounded curvature potential. -/
theorem hodgeLaplacianTwoFormL2_spectralH2_estimate
    (g : SmoothRiemannianMetric I M) (u : (hodgeLaplacianTwoFormL2 g).domain) :
    ∃ v : TensorHs g 0 2 2,
      tensorHsToL2 (tensorResolventL2_isCompactOperator g 0 2)
          (by norm_num : (0 : ℝ) ≤ 2) v =
        ((u : (tensorL2AlternatingProjection g 2).range) : TensorL2 0 2 g) ∧
      ‖v‖ ≤ ‖hodgeLaplacianTwoFormL2 g u‖ +
        (‖tensorL2TwoFormCurvaturePotential g‖ + 1) *
          ‖(u : (tensorL2AlternatingProjection g 2).range)‖ := by
  let f := hodgeLaplacianTwoFormL2 g u +
    (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) •
      (u : (tensorL2AlternatingProjection g 2).range)
  have hf : twoFormCurvatureShiftedResolvent g f = u :=
    twoFormCurvatureShiftedResolvent_hodgeLaplacianTwoFormL2 g u
  let z : TensorL2 0 2 g := (hodgeLaplacianTwoFormL2 g u : TensorL2 0 2 g) +
    ((u : (tensorL2AlternatingProjection g 2).range) : TensorL2 0 2 g) -
      tensorL2TwoFormCurvaturePotential g u
  have hR := congrArg (TensorH1ComplToTensorL2 g 0 2)
    (twoFormCurvatureShiftedSolution_eq_tensorResolvent g f)
  change (twoFormCurvatureShiftedResolvent g f : TensorL2 0 2 g) =
    tensorResolventL2 g 0 2 ((f : TensorL2 0 2 g) -
      tensorL2TwoFormCurvaturePotential g (twoFormCurvatureShiftedResolvent g f) -
      ‖alternatingL2TwoFormCurvaturePotential g‖ •
        (twoFormCurvatureShiftedResolvent g f : TensorL2 0 2 g)) at hR
  rw [hf] at hR
  have hz : (f : TensorL2 0 2 g) - tensorL2TwoFormCurvaturePotential g u -
      ‖alternatingL2TwoFormCurvaturePotential g‖ •
        ((u : (tensorL2AlternatingProjection g 2).range) : TensorL2 0 2 g) = z := by
    change ((hodgeLaplacianTwoFormL2 g u : TensorL2 0 2 g) +
      (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) •
        ((u : (tensorL2AlternatingProjection g 2).range) : TensorL2 0 2 g)) -
      tensorL2TwoFormCurvaturePotential g u -
      ‖alternatingL2TwoFormCurvaturePotential g‖ •
        ((u : (tensorL2AlternatingProjection g 2).range) : TensorL2 0 2 g) = _
    dsimp only [z]
    module
  rw [hz] at hR
  refine ⟨tensorResolventToH2 g 0 2 z, ?_, ?_⟩
  · rw [tensorResolventToH2_toL2_apply]
    exact hR.symm
  rw [tensorResolventToH2_norm]
  calc
    ‖z‖ ≤ ‖(hodgeLaplacianTwoFormL2 g u : TensorL2 0 2 g) +
        ((u : (tensorL2AlternatingProjection g 2).range) : TensorL2 0 2 g)‖ +
        ‖tensorL2TwoFormCurvaturePotential g u‖ := norm_sub_le _ _
    _ ≤ (‖hodgeLaplacianTwoFormL2 g u‖ +
        ‖(u : (tensorL2AlternatingProjection g 2).range)‖) +
        ‖tensorL2TwoFormCurvaturePotential g‖ *
          ‖(u : (tensorL2AlternatingProjection g 2).range)‖ :=
      add_le_add (norm_add_le _ _) ((tensorL2TwoFormCurvaturePotential g).le_opNorm _)
    _ = _ := by ring

end IndexTheory.Analysis
