import Continuation.SignatureSpectralStar.EnergyStar
import Continuation.SignatureHodgeRealization.Realization

/-! The Hodge star intertwines the native curvature resolvent and the full unbounded Hodge graph. -/
noncomputable section
open DifferentialGeometry
open scoped Manifold ContDiff RealInnerProductSpace
namespace IndexTheory.Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [BoundarylessManifold I M]
variable (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)

/-- Applying star to the actual energy solution solves the starred forcing equation. -/
theorem metricHodgeStarH1_shiftedSolution (f : (tensorL2AlternatingProjection g 2).range) :
    metricHodgeStarTwoFormH1 g o (twoFormCurvatureShiftedSolution g f) =
      twoFormCurvatureShiftedSolution g (metricHodgeStarTwoFormL2 g o f) := by
  let j := alternatingTensorInclusion g 2
  let W := alternatingL2TwoFormCurvaturePotential g
  let c := ‖W‖ + 1
  let A := metricHodgeStarTwoFormH1 g o
  let S := metricHodgeStarTwoFormL2 g o
  let u := twoFormCurvatureShiftedSolution g f
  let Q := shiftedPotentialForm j W c
  refine shiftedPotentialSolution_unique j W le_rfl (S f) (A u) (fun v => ?_)
  change Q (A u) v = ⟪S f, j v⟫
  calc
    Q (A u) v = Q (A u) (A (A v)) :=
      congrArg (Q (A u)) (metricHodgeStarTwoFormH1_apply_twice g o v).symm
    _ = Q u (A v) := shiftedPotentialForm_hodgeStarH1 g o u (A v)
    _ = ⟪f, j (A v)⟫ := shiftedPotentialSolution_spec j W le_rfl f (A v)
    _ = ⟪f, S (j v)⟫ := congrArg (fun x => inner ℝ f x) (metricHodgeStarTwoFormH1_inclusion g o v)
    _ = ⟪S f, j v⟫ := ((metricHodgeStarTwoFormL2_isSelfAdjoint g o).isSymmetric f (j v)).symm

/-- On the entire alternating L² space the true shifted resolvent commutes with geometric star. -/
theorem metricHodgeStarL2_shiftedResolvent (f : (tensorL2AlternatingProjection g 2).range) :
    metricHodgeStarTwoFormL2 g o (twoFormCurvatureShiftedResolvent g f) =
      twoFormCurvatureShiftedResolvent g (metricHodgeStarTwoFormL2 g o f) := by
  change metricHodgeStarTwoFormL2 g o
    (alternatingTensorInclusion g 2 (twoFormCurvatureShiftedSolution g f)) = _
  rw [← metricHodgeStarTwoFormH1_inclusion, metricHodgeStarH1_shiftedSolution]
  rfl

/-- Star preserves and reflects the graph of the actual unshifted Hodge operator. -/
theorem hodgeLaplacianTwoFormL2_graph_star_iff
    (u w : (tensorL2AlternatingProjection g 2).range) :
    (metricHodgeStarTwoFormL2 g o u, metricHodgeStarTwoFormL2 g o w) ∈
        (hodgeLaplacianTwoFormL2 g).graph ↔ (u, w) ∈ (hodgeLaplacianTwoFormL2 g).graph := by
  rw [mem_hodgeLaplacianTwoFormL2_graph_iff, mem_hodgeLaplacianTwoFormL2_graph_iff,
    ← map_smul, ← map_add, ← metricHodgeStarL2_shiftedResolvent]
  exact (metricHodgeStarTwoFormL2 g o).injective.eq_iff

end IndexTheory.Analysis
