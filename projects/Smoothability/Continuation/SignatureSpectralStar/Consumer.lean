import Continuation.SignatureSpectralStar.All

/-! In particular, an anti-self-dual L² initial form stays anti-self-dual at all times. -/
noncomputable section
open DifferentialGeometry IndexTheory.Analysis
open scoped Manifold ContDiff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [BoundarylessManifold I M]

example (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (t : ℝ) (ht : 0 ≤ t) (f : (tensorL2AlternatingProjection g 2).range)
    (hf : metricHodgeStarTwoFormL2 g o f = -f) :
    metricHodgeStarTwoFormL2 g o (twoFormHeatSemigroup g o t f) =
      -(twoFormHeatSemigroup g o t f) := by
  rw [metricHodgeStarL2_heatSemigroup g o t ht, hf, map_neg]
