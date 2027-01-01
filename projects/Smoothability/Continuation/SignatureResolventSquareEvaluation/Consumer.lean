import Continuation.SignatureResolventSquareEvaluation.All

/-! One graph-norm constant controls all pointwise differences of smooth images. -/
noncomputable section
open Bundle MeasureTheory Set TopologicalSpace TauCeti DifferentialGeometry IndexTheory.Donaldson
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold ContDiff
open IndexTheory.Analysis
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ Model4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M] [BoundarylessManifold I M]

example (g : SmoothRiemannianMetric I M) :
    let R := twoFormCurvatureShiftedResolvent g
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f h : (tensorL2AlternatingProjection g 2).range)
      (α β : DifferentialForm I M 2), smoothFormToAlternatingL2 g 2 α = R (R f) →
      smoothFormToAlternatingL2 g 2 β = R (R h) → ∀ x,
      inner0S g x 2 (((α - β) x).toContinuousMultilinearMap)
        (((α - β) x).toContinuousMultilinearMap) ≤
        C * ‖f - h‖ ^ 2 := by
  obtain ⟨C, hC, hb⟩ := exists_uniform_shiftedResolventSq_fiber_bound g
  refine ⟨C, hC, fun f h α β hf hh => hb (f - h) (α - β) ?_⟩
  let j := smoothFormToAlternatingL2 g 2
  let R := twoFormCurvatureShiftedResolvent g
  exact ((j.map_sub α β).trans (congrArg₂ (· - ·) hf hh)).trans ((R.comp R).map_sub f h).symm
