import Continuation.SignatureHodgeSpectrum.All

/-! Two solutions remain within their initial distance for all nonnegative times. -/
noncomputable section
open DifferentialGeometry IndexTheory.Analysis
open scoped Manifold ContDiff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [BoundarylessManifold I M]

example (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    {t : ℝ} (ht : 0 ≤ t) (u v : (tensorL2AlternatingProjection g 2).range) :
    dist (twoFormHeatSemigroup g o t u) (twoFormHeatSemigroup g o t v) ≤ dist u v := by
  rw [dist_eq_norm, dist_eq_norm, ← map_sub]
  exact (twoFormHeatSemigroup g o).norm_apply_le ht (u - v)
