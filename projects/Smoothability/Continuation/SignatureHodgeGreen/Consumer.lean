import Continuation.SignatureHodgeGreen.All

/-! Forcing perpendicular to the harmonic modes is solved exactly by Green. -/
noncomputable section
open DifferentialGeometry IndexTheory.Analysis
open Module.End
open scoped Manifold ContDiff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [BoundarylessManifold I M]

example (g : SmoothRiemannianMetric I M) (f : (tensorL2AlternatingProjection g 2).range)
    (hf : f ∈ (eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap
      (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)⁻¹)ᗮ) :
    ∃ u : (hodgeLaplacianTwoFormL2 g).domain, hodgeLaplacianTwoFormL2 g u = f := by
  refine ⟨⟨twoFormCurvatureGreen g f, twoFormCurvatureGreen_mem_hodgeLaplacianTwoFormL2_domain g f⟩,
    ?_⟩
  let K := eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap
    (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)⁻¹
  have hzero : K.starProjection f = 0 := K.starProjection_apply_eq_zero_iff.mpr hf
  rw [hodgeLaplacianTwoFormL2_twoFormCurvatureGreen, hzero, sub_zero]
