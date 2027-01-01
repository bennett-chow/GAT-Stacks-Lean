import Continuation.SignatureMetricTraceDerivative.TraceDerivative

/-! Trace differentiation for the original metric covariant derivative. -/
noncomputable section
open Bundle DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor.RSTensor
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

theorem metricNabla0S_metricTraceFirstTwoField {s : ℕ}
    (g : SmoothRiemannianMetric I M)
    (A : Tensor0SField ∞ (s + 2) (I := I) (M := M))
    {ι : Type*} [Fintype ι] [DecidableEq ι] (x : M)
    (b : Module.Basis ι ℝ (TangentSpace I x)) (gInv : ι → ι → ℝ)
    (hinv : MetricInverseInBasis g x b gInv)
    (X : TangentSpace I x) (tail : Fin s → TangentSpace I x) :
    metricNabla0S g (metricTraceFirstTwoField g A) x (Fin.cons X tail) =
      ∑ i, ∑ j, gInv i j * metricNabla0S g A x
        (Fin.cons X (metricTraceInput (b i) (b j) tail)) :=
  nabla_metricTraceFirstTwo0S (metricCov g) g
    (Geometry.Connection.leviCivitaConnectionOfMetric_isMetricCompatible g) A b gInv hinv X tail

theorem metricNabla0S_metricTraceFirstTwoField_orthonormal {s : ℕ}
    (g : SmoothRiemannianMetric I M)
    (A : Tensor0SField ∞ (s + 2) (I := I) (M := M))
    {ι : Type*} [Fintype ι] [DecidableEq ι] (x : M)
    (b : Module.Basis ι ℝ (TangentSpace I x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (X : TangentSpace I x) (tail : Fin s → TangentSpace I x) :
    metricNabla0S g (metricTraceFirstTwoField g A) x (Fin.cons X tail) =
      ∑ i, metricNabla0S g A x (Fin.cons X (Fin.cons (b i) (Fin.cons (b i) tail))) :=
  nabla_metricTraceFirstTwo0S_orthonormal (metricCov g) g
    (Geometry.Connection.leviCivitaConnectionOfMetric_isMetricCompatible g) x A b hb X tail

end DifferentialGeometry.PDE.RicciFlow
