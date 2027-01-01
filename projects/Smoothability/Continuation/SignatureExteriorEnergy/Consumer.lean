import Continuation.SignatureExteriorEnergy.All

/-! Exact normalizations on the smooth alternating spaces. -/
noncomputable section
open DifferentialGeometry IndexTheory IndexTheory.Analysis
open scoped Manifold ContDiff RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M]

example (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α β : DifferentialForm I M 2) :
    ⟪smoothFormToAlternatingL2 g 2 (metricHodgeStarTwoForm g o α),
      smoothFormToAlternatingL2 g 2 (metricHodgeStarTwoForm g o β)⟫ =
      2 * metricFormL2Inner g α β := by
  rw [smoothFormToAlternatingL2_inner, metricFormL2Inner_hodgeStarTwoForm]
  norm_num [Nat.factorial]

example (g : SmoothRiemannianMetric I M) (α : DifferentialForm I M 3) :
    ⟪smoothFormToAlternatingL2 g 3 α, smoothFormToAlternatingL2 g 3 α⟫ =
      6 * metricFormL2Inner g α α := by
  rw [smoothFormToAlternatingL2_inner]
  norm_num [Nat.factorial]
