import Continuation.SignatureHodgePositivity.All

/-! Exact ordered-norm weights for the unshifted energy and full-domain positivity. -/
noncomputable section
open DifferentialGeometry IndexTheory IndexTheory.Analysis
open DifferentialGeometry.DifferentialForm
open scoped Manifold ContDiff RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [BoundarylessManifold I M]

example (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α : DifferentialForm I M 2) :
    ⟪smoothFormToAlternatingL2 g 2 (metricHodgeLaplacianTwoForm g o α),
      smoothFormToAlternatingL2 g 2 α⟫ =
      2 * ‖smoothFormToAlternatingL2 g 1 (metricCodifferentialTwoForm g o α)‖ ^ 2 +
      (1 / 3) * ‖smoothFormToAlternatingL2 g 3 (exteriorDerivative α)‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  rw [smoothFormToAlternatingL2_inner, smoothFormToAlternatingL2_inner,
    smoothFormToAlternatingL2_inner, metricHodgeLaplacianTwoForm_energy]
  norm_num [Nat.factorial]
  ring

example (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (u : (hodgeLaplacianTwoFormL2 g).domain) (r : ℝ)
    (hu : (u : (tensorL2AlternatingProjection g 2).range) ≠ 0)
    (he : hodgeLaplacianTwoFormL2 g u = r • (u : (tensorL2AlternatingProjection g 2).range)) :
    0 ≤ r := by
  have hp := hodgeLaplacianTwoFormL2_inner_nonneg g o u
  rw [he, real_inner_smul_left (u : (tensorL2AlternatingProjection g 2).range) _ r] at hp
  exact nonneg_of_mul_nonneg_left hp (real_inner_self_pos.mpr hu)
