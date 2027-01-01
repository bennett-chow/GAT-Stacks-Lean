import Continuation.SignaturePointwiseMetric.All
import Continuation.SignatureTensorMetrics.ExteriorComparison

/-! Consumers for the actual coordinate metric, normalization and all-degree definiteness. -/
noncomputable section
open Bundle Manifold DifferentialGeometry.Tensor0SBundle DifferentialGeometry.TensorMetric
open DifferentialGeometry
open scoped Manifold ContDiff RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

example (g : SmoothRiemannianMetric I M) (x : M)
    (a b : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :
    covariantTensorInnerPointwise 2 g x
        (Tensor0SSpace.toModel a.toContinuousMultilinearMap)
        (Tensor0SSpace.toModel b.toContinuousMultilinearMap) =
      (letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
       2 * ⟪(exteriorPower.musicalEquiv 2).symm a,
        (exteriorPower.musicalEquiv 2).symm b⟫) := by
  exact (covariantTensorInnerPointwise_toModel_eq_inner0S g x 2
    a.toContinuousMultilinearMap b.toContinuousMultilinearMap).trans
      (inner0S_two_alternating_eq_two_mul_inner g x a b)

example (g : SmoothRiemannianMetric I M) (r s : ℕ) (x : M)
    (S T : TensorRSModel r s ℝ E) :
    tensorPointwiseNorm g r s x (S - T) = 0 ↔ S = T := by
  rw [tensorPointwiseNorm, Real.sqrt_eq_zero
    (tensorInnerPointwise_nonneg g r s x (S - T)), tensorInnerPointwise_eq_zero_iff,
    sub_eq_zero]

example (g : SmoothRiemannianMetric I M) (x : M) :
    covariantTensorInnerPointwise 0 g x
        (ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => E) (2 : ℝ))
        (ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => E) (3 : ℝ)) = 6 := by
  norm_num [covariantTensorInnerPointwise]
