import Continuation.SignatureHodgeRealization.All

/-! The closed graph contains the smooth differential graph and detects its zero fiber. -/
noncomputable section
open DifferentialGeometry IndexTheory IndexTheory.Analysis
open scoped Manifold ContDiff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

example (g : SmoothRiemannianMetric I M) (w : (tensorL2AlternatingProjection g 2).range) :
    (0, w) ∈ (hodgeLaplacianTwoFormL2 g).graph ↔ w = 0 := by
  rw [mem_hodgeLaplacianTwoFormL2_graph_iff, smul_zero, add_zero]
  exact (twoFormCurvatureShiftedResolvent_injective g).eq_iff' (map_zero _)

example [BoundarylessManifold I M] (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) (α : DifferentialForm I M 2) :
    (smoothFormToAlternatingL2 g 2 α,
      smoothFormToAlternatingL2 g 2 (metricHodgeLaplacianTwoForm g o α)) ∈
        (hodgeLaplacianTwoFormL2 g).graph := by
  apply (hodgeLaplacianTwoFormL2 g).mem_graph_iff.mpr
  exact ⟨⟨_, smoothFormToAlternatingL2_mem_hodgeLaplacianTwoFormL2_domain g o α⟩,
    rfl, hodgeLaplacianTwoFormL2_smoothFormToAlternatingL2 g o α⟩
