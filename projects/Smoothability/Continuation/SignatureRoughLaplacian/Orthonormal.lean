import Continuation.SignatureRoughLaplacian.RoughField
/-! Original coordinate and metric-trace producers, retained on native bundles. -/
noncomputable section
open Bundle Set DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff Topology BigOperators
namespace DifferentialGeometry.Geometry.Operator
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  tangentSpaceNormedSpace x

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor.Coordinates

theorem metricTraceFirstTwo0STensor_apply_orthonormal {s : ℕ}
    (g : SmoothRiemannianMetric I M) (x : M) (A : Tensor0SSpace (s + 2) I x)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (TangentSpace I x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (v : Fin s → TangentSpace I x) :
    metricTraceFirstTwo0STensor g A v =
      ∑ i, A (Fin.cons (b i) (Fin.cons (b i) v)) := by
  rw [metricTraceFirstTwo0STensor_apply, metricTraceFirstTwo0SAt,
    metricTracePair0SAt_eq_sum_orthonormalBasis g x b hb]
  apply Finset.sum_congr rfl
  intro i _
  rw [freezeFirstTwo0S_apply]
  rfl

end DifferentialGeometry.Geometry.Operator
namespace DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.Geometry.Operator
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
      ∑ i, A x (Fin.cons (b i) (Fin.cons (b i) v)) :=
  metricTraceFirstTwo0STensor_apply_orthonormal g x (A x) b hb v

end DifferentialGeometry.Tensor.RSTensor
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.Geometry.Operator
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

theorem roughLap0SField_apply_orthonormal {s : ℕ}
    (g : SmoothRiemannianMetric I M) (x : M)
    (A : Tensor0SField (I := I) (M := M) (n := ∞) s)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (TangentSpace I x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (v : Fin s → TangentSpace I x) :
    roughLap0SField g A x v =
      ∑ i, metricNabla0S g (metricNabla0S g A) x (Fin.cons (b i) (Fin.cons (b i) v)) :=
  metricTraceFirstTwoField_apply_orthonormal g x _ b hb v

end DifferentialGeometry.PDE.RicciFlow
