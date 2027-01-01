/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.HeatHessianTensorDerivative
import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.MetricComparison
import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.HessianNorm

/-! # Actual two-sided Hessian bound from its intrinsic square -/
noncomputable section
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff BigOperators
namespace RicciFlow.Geometry.Operator
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- Intrinsic Hessian square control gives a two-sided quadratic-form bound,
for every tangent vector, with no choice of preferred coordinates. -/
theorem abs_hessian_le_sqrt_hessian_square
    (g : SmoothRiemannianMetric I M) {u : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u) (x : M) (v : TangentSpace I x) :
    |hessFun g u x v v| ≤ Real.sqrt (chartHessFrobeniusSq g u x) * g.inner x v v := by
  classical
  obtain ⟨basis, horth⟩ := exists_orthonormal_basis g x
  let H := metricNabla0S g (duSec u hu)
  have hb := abs_apply_le_sqrt_normSq0S g x 2 basis horth (H x) (vec2 v v)
  have hn : normSq0S g x 2 (H x) = chartHessFrobeniusSq g u x := hessSec_normSq g hu x
  rw [hn] at hb
  simpa only [H, metricNabla_differential_eq_hessFun, Fin.prod_univ_two,
    vec2, Matrix.cons_val_zero, Matrix.cons_val_one, ite_self,
    Real.mul_self_sqrt (metric_inner_self_nonneg g x v)] using hb

end RicciFlow.Geometry.Operator
