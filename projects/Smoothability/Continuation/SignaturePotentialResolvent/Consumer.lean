import Continuation.SignaturePotentialResolvent.All
import Continuation.SignatureAlternatingH1.FormRange

/-! Public consumers of the original geometric potential and weak resolvent. -/
noncomputable section
open Bundle Manifold DifferentialGeometry DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open IndexTheory IndexTheory.Analysis
open scoped Manifold ContDiff RealInnerProductSpace InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M]

example (g : SmoothRiemannianMetric I M) (α : DifferentialForm I M 2) :
    alternatingL2TwoFormCurvaturePotential g (smoothFormToAlternatingL2 g 2 α) =
      smoothFormToAlternatingL2 g 2 (smoothTwoFormCurvaturePotential g α) := by
  apply Subtype.ext
  exact tensorL2TwoFormCurvaturePotential_smoothFormToTensor g α

example (g : SmoothRiemannianMetric I M)
    (f h : (tensorL2AlternatingProjection g 2).range) :
    ‖twoFormCurvatureShiftedSolution g f - twoFormCurvatureShiftedSolution g h‖ ≤
      ‖f - h‖ ∧
    ‖twoFormCurvatureShiftedResolvent g f - twoFormCurvatureShiftedResolvent g h‖ ≤
      ‖f - h‖ := by
  rw [← map_sub, ← map_sub]
  exact ⟨twoFormCurvatureShiftedSolution_norm_le g (f - h),
    twoFormCurvatureShiftedResolvent_norm_le g (f - h)⟩

example (g : SmoothRiemannianMetric I M) (α β : DifferentialForm I M 2)
    (h : twoFormCurvatureShiftedResolvent g (smoothFormToAlternatingL2 g 2 α) =
      twoFormCurvatureShiftedResolvent g (smoothFormToAlternatingL2 g 2 β)) : α = β := by
  exact smoothFormToAlternatingL2_injective g 2
    (twoFormCurvatureShiftedResolvent_injective g h)
