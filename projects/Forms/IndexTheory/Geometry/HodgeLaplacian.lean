import IndexTheory.Geometry.MetricCodifferential
import DifferentialGeometry.Tensor.Exterior.Basic

/-! # The geometric Hodge Laplacian in every degree -/
noncomputable section
set_option autoImplicit false
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff BigOperators
namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- The nonnegative geometric Hodge Laplacian in each degree.  Degree zero
contains only the term `δ₁d₀`; successor degrees contain both terms. -/
def metricHodgeLaplacian [BoundarylessManifold I M] (g : SmoothRiemannianMetric I M) :
    (k : ℕ) → DifferentialForm I M k →ₗ[ℝ] DifferentialForm I M k
  | 0 => (metricCodifferential g 0).comp (DifferentialForm.exteriorDerivativeLinearMap 0)
  | k + 1 => (DifferentialForm.exteriorDerivativeLinearMap k).comp (metricCodifferential g k) +
      (metricCodifferential g (k + 1)).comp (DifferentialForm.exteriorDerivativeLinearMap (k + 1))

/-- There is no artificial negative-degree summand in the scalar Laplacian. -/
theorem metricHodgeLaplacian_zero_apply [BoundarylessManifold I M]
    (g : SmoothRiemannianMetric I M) (α : DifferentialForm I M 0) :
    metricHodgeLaplacian g 0 α = metricCodifferential g 0 (DifferentialForm.exteriorDerivative α) := rfl

/-- The successor-degree Laplacian is the sum of the two compositions of the
actual exterior derivative and the metric codifferential. -/
theorem metricHodgeLaplacian_succ_apply [BoundarylessManifold I M]
    (g : SmoothRiemannianMetric I M) (k : ℕ) (α : DifferentialForm I M (k + 1)) :
    metricHodgeLaplacian g (k + 1) α =
      DifferentialForm.exteriorDerivative (metricCodifferential g k α) +
        metricCodifferential g (k + 1) (DifferentialForm.exteriorDerivative α) := rfl

end IndexTheory
