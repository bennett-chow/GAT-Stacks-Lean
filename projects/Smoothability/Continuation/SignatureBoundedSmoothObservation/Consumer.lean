import Continuation.SignatureBoundedSmoothObservation.All
import Continuation.SignaturePositiveHeatSmoothing.Global

/-! Bounded scalar evaluation of native positive-time heat in the compact uniform norm. -/
noncomputable section
open DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff

open IndexTheory.Analysis
variable {ι : Type*} [Fintype ι]
local notation "Eucl[" t "]" => EuclideanSpace ℝ t
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ Eucl[ι] H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [BoundarylessManifold I M]


example (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) {t : ℝ} (ht : 0 < t)
    (B : Tensor0SField ∞ 2 (I := I) (M := M)) :
    ∃ T : (tensorL2AlternatingProjection g 2).range →L[ℝ] C(M, ℝ),
      ∀ f (α : DifferentialForm I M 2),
        smoothFormToAlternatingL2 g 2 α = twoFormHeatSemigroup g o t f →
        ∀ x, T f x = inner0S g x 2 ((α x).toContinuousMultilinearMap) (B x) :=
  DifferentialGeometry.Analysis.Parabolic.TensorSpectral.exists_bounded_smooth_observation g
    (twoFormHeatSemigroup g o t) (exists_smoothForm_twoFormHeatSemigroup g o ht) B
