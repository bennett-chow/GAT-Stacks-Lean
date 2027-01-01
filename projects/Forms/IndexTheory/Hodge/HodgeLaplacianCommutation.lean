import IndexTheory.Hodge.HodgeEnergy

/-! # The actual all-degree Hodge Laplacian commutes with the differentials -/
noncomputable section
open Manifold DifferentialGeometry DifferentialGeometry.DifferentialForm
open scoped Manifold ContDiff
namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [I.Boundaryless]

omit [CompactSpace M] in
/-- The Hodge Laplacian commutes with the existing exterior derivative, including
its degree-zero endpoint. -/
theorem metricHodgeLaplacian_exteriorDerivative
    (g : SmoothRiemannianMetric I M) (k : ℕ) (α : DifferentialForm I M k) :
    metricHodgeLaplacian g (k + 1) (exteriorDerivative α) =
      exteriorDerivative (metricHodgeLaplacian g k α) := by
  cases k with
  | zero =>
    rw [metricHodgeLaplacian_succ_apply, metricHodgeLaplacian_zero_apply,
      exteriorDerivative_sq, map_zero, add_zero]
  | succ k =>
    rw [metricHodgeLaplacian_succ_apply, metricHodgeLaplacian_succ_apply,
      exteriorDerivative_sq, map_zero, add_zero, exteriorDerivative_add,
      exteriorDerivative_sq, zero_add]

/-- The Hodge Laplacian commutes with the actual successor-indexed codifferential. -/
theorem metricHodgeLaplacian_metricCodifferential
    (g : SmoothRiemannianMetric I M) (k : ℕ) (α : DifferentialForm I M (k + 1)) :
    metricHodgeLaplacian g k (metricCodifferential g k α) =
      metricCodifferential g k (metricHodgeLaplacian g (k + 1) α) := by
  cases k with
  | zero =>
    rw [metricHodgeLaplacian_zero_apply, metricHodgeLaplacian_succ_apply,
      map_add, metricCodifferential_sq, add_zero]
  | succ k =>
    rw [metricHodgeLaplacian_succ_apply, metricHodgeLaplacian_succ_apply,
      metricCodifferential_sq, map_add, metricCodifferential_sq, add_zero]
    have hd0 : exteriorDerivative (0 : DifferentialForm I M k) = 0 :=
      (exteriorDerivativeLinearMap k).map_zero
    rw [hd0, zero_add]

end IndexTheory
