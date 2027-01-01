import DifferentialGeometry.Geometry.Connection.MetricTrace.CovariantDerivative

noncomputable section
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff BigOperators

namespace DifferentialGeometry.Tensor.RSTensor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

/-- In an orthonormal basis, tracing the first two tensor slots is their diagonal sum. -/
theorem metricTraceFirstTwoField_apply_orthonormal {s : ℕ}
    (g : SmoothRiemannianMetric I M) (x : M)
    (A : Tensor0SField (I := I) (M := M) (n := ∞) (s + 2))
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (TangentSpace I x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (v : Fin s → TangentSpace I x) :
    metricTraceFirstTwoField g A x v =
      ∑ i, A x (Fin.cons (b i) (Fin.cons (b i) v)) := by
  rw [metricTraceFirstTwoField_apply, metricTraceFirstTwo0STensor_apply,
    metricTraceFirstTwo0SAt_eq_sum_basis g b _ (metricInverseInBasis_of_orthonormal g b hb)]
  simp [metricTrace0S2InBasis, identityInvMetric, diagonalInvMetric]
  rfl

/-- A metric-compatible covariant derivative commutes with metric trace,
expressed in any orthonormal basis and every tensor degree. -/
theorem nabla_metricTraceFirstTwo0S_orthonormal [T2Space M] {s : ℕ}
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (g : SmoothRiemannianMetric I M) (hmc : IsMetricCompatible cov g) (x : M)
    (A : Tensor0SField (I := I) (M := M) (n := ∞) (s + 2))
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (TangentSpace I x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (X : TangentSpace I x) (v : Fin s → TangentSpace I x) :
    totalNabla0SFun s cov (metricTraceFirstTwoField g A) x (Fin.cons X v) =
      ∑ i, totalNabla0SFun (s + 2) cov A x
        (Fin.cons X (Fin.cons (b i) (Fin.cons (b i) v))) := by
  rw [nabla_metricTraceFirstTwo0S cov g hmc A b _
    (metricInverseInBasis_of_orthonormal g b hb)]
  simp [identityInvMetric, diagonalInvMetric]
  rfl

end DifferentialGeometry.Tensor.RSTensor
