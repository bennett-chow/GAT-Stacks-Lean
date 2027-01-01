import Continuation.SignatureHodgeCore.All

/-! Native consequences on completed tensors and on smooth geometric Hodge eigenforms. -/
noncomputable section
open DifferentialGeometry DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral IndexTheory.Analysis
open IndexTheory
open scoped Manifold ContDiff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M] [BoundarylessManifold I M]

example (g : SmoothRiemannianMetric I M) (k : ℕ) (v : TensorH1Compl g 0 k) :
    TensorH1ComplToTensorL2 g 0 k v = 0 ↔ v = 0 := by
  rw [← (TensorH1ComplToTensorL2_injective_covariant g k).eq_iff (a := v) (b := 0), map_zero]

example (g : SmoothRiemannianMetric I M) (k : ℕ)
    (u v : (tensorH1AlternatingProjection g k).range)
    (h : alternatingTensorInclusion g k u = alternatingTensorInclusion g k v) : ‖u - v‖ = 0 := by
  rw [alternatingTensorInclusion_injective g k h, sub_self, norm_zero]

example (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α : DifferentialForm I M 2) (r : ℝ) (hα : metricHodgeLaplacianTwoForm g o α = r • α) :
    (r + (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)) •
        twoFormCurvatureShiftedResolvent g (smoothFormToAlternatingL2 g 2 α) =
      smoothFormToAlternatingL2 g 2 α := by
  have h := twoFormCurvatureShiftedResolvent_metricHodgeLaplacian g o α
  rw [hα, ← add_smul r (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) α,
    map_smul, map_smul] at h
  exact h
