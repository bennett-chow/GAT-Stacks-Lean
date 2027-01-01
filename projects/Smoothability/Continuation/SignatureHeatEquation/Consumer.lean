import Continuation.SignatureHeatEquation.All

/-! The generator acting on any positive-time heat evolution satisfies the spectral estimate. -/
noncomputable section
open DifferentialGeometry IndexTheory.Analysis
open scoped Manifold ContDiff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [BoundarylessManifold I M]

example (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    {t : ℝ} (ht : 0 < t) (f : (tensorL2AlternatingProjection g 2).range) :
    ‖hodgeLaplacianTwoFormL2 g
      ⟨twoFormHeatSemigroup g o t f,
        twoFormHeatSemigroup_mem_hodgeLaplacianTwoFormL2_domain g o ht f⟩‖ ≤
      1 / (Real.exp 1 * t) * ‖f‖ := by
  rw [hodgeLaplacianTwoFormL2_heatSemigroup, norm_neg]
  exact ((twoFormHeatSemigroupDeriv g o t ht).le_opNorm f).trans
    (mul_le_mul_of_nonneg_right (twoFormHeatSemigroupDeriv_opNorm_le g o t ht) (norm_nonneg f))
