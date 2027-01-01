import Continuation.SignaturePositiveHeatSmoothing.All

/-! A single smooth form represents the heat solution at positive half-time. -/
noncomputable section
open DifferentialGeometry
open scoped Manifold ContDiff

open IndexTheory.Analysis
variable {ι : Type*} [Fintype ι]
local notation "Eucl[" t "]" => EuclideanSpace ℝ t
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ Eucl[ι] H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [BoundarylessManifold I M]


example (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) {t : ℝ} (ht : 0 < t)
    (f : (tensorL2AlternatingProjection g 2).range) :
    ∃ α : DifferentialForm I M 2, smoothFormToAlternatingL2 g 2 α =
      twoFormHeatSemigroup g o (t / 2) f :=
  exists_smoothForm_twoFormHeatSemigroup g o (half_pos ht) f
