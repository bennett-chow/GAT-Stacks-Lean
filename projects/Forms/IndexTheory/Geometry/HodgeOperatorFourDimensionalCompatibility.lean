import IndexTheory.Geometry.MetricCodifferential
import IndexTheory.Geometry.HodgeLaplacian
import IndexTheory.Connection.CodifferentialCovariant
import IndexTheory.Connection.CodifferentialThreeFormCovariant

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


variable [I.Boundaryless]

/-- The general successor-indexed codifferential recovers the established
four-dimensional two-form operator exactly. -/
theorem metricCodifferential_eq_twoForm
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) :
    metricCodifferential g 1 = metricCodifferentialTwoForm g o := by
  ext α x v
  have hv : v = ![v 0] := by funext i; fin_cases i; rfl
  rw [hv, metricCodifferential_apply, metricCodifferentialTwoForm_eq_neg_trace]

/-- The same general operator recovers the established three-form
codifferential used by the four-dimensional signature proof. -/
theorem metricCodifferential_eq_threeForm
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) :
    metricCodifferential g 2 = metricCodifferentialThreeForm g o := by
  ext α x v
  have hv : v = ![v 0, v 1] := by funext i; fin_cases i <;> rfl
  rw [hv, metricCodifferential_apply, metricCodifferentialThreeForm_eq_neg_trace]

/-- The old four-dimensional two-form Laplacian is precisely the specialization
of the general geometric Laplacian, with no change of its differential operators. -/
theorem metricHodgeLaplacian_eq_twoForm
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) :
    metricHodgeLaplacian g 2 = metricHodgeLaplacianTwoForm g o := by
  change (DifferentialForm.exteriorDerivativeLinearMap 1).comp (metricCodifferential g 1) +
    (metricCodifferential g 2).comp (DifferentialForm.exteriorDerivativeLinearMap 2) = _
  rw [metricCodifferential_eq_twoForm g o, metricCodifferential_eq_threeForm g o]
  rfl

end IndexTheory
