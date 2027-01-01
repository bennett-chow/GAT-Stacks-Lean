import IndexTheory.Geometry.MetricFormPairing
import DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetricCongr

/-! # Pointwise conversion between tensor and exterior metrics -/
noncomputable section
open Manifold DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff BigOperators

namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

/-- The inherited tensor metric on alternating k-tensors is k! times the
exterior metric, including degree zero and degrees above the dimension. -/
theorem inner0S_eq_factorial_mul_metricExteriorInnerAt {k : ℕ}
    (g : SmoothRiemannianMetric I M) (x : M)
    (α β : TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) :
    inner0S g x k α.toContinuousMultilinearMap β.toContinuousMultilinearMap =
      (k.factorial : ℝ) * metricExteriorInnerAt g x α β := by
  obtain ⟨b, hb⟩ := exists_orthonormal_basis g x
  erw [inner0S_identity_eq_sum g x k b
    (metricInverseInBasis_of_orthonormal g b hb)]
  exact (factorial_mul_metricExteriorInnerAt g x b hb α β).symm

end IndexTheory
