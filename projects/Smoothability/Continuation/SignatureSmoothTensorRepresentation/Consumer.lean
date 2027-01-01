import Continuation.SignatureSmoothTensorRepresentation.All

/-! The actual unshifted kernel consists of smooth ordinary two-form images. -/
noncomputable section
open Bundle Set MeasureTheory TopologicalSpace TauCeti DifferentialGeometry Smoothability
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped ContDiff Manifold
open IndexTheory.Analysis
variable {ι : Type*} [Fintype ι]
local notation "Eucl[" t "]" => EuclideanSpace ℝ t
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ Eucl[ι] H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [BoundarylessManifold I M]


example (g : SmoothRiemannianMetric I M) (u : (hodgeLaplacianTwoFormL2 g).domain)
    (hu : hodgeLaplacianTwoFormL2 g u = 0) :
    ∃ α : DifferentialForm I M 2, smoothFormToAlternatingL2 g 2 α =
      (u : (tensorL2AlternatingProjection g 2).range) :=
  exists_smoothForm_of_hodgeMode g u 0 (by simpa only [zero_smul] using hu)
