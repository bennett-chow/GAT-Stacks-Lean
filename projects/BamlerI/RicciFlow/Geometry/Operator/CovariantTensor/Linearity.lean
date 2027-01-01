/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.CovariantTensor.Product
import DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor.Metric
/-! # Linearity and metric parallelism of the actual rough tensor Laplacian -/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Set Filter MeasureTheory Manifold
open scoped Topology Manifold ContDiff BigOperators
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor.RSTensor
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
namespace RicciFlow.Geometry.Operator

/-- The actual rough Levi-Civita tensor Laplacian preserves subtraction. -/
theorem roughLap_tensor_sub {q : ℕ} (g : SmoothRiemannianMetric I M)
    (A B : Tensor0SField (I := I) (M := M) ∞ q) :
    roughLap0SField g (A - B) = roughLap0SField g A - roughLap0SField g B := by
  simp only [roughLap0SField, metricNabla0S_sub, covDiv0SField_sub]

/-- The actual rough tensor Laplacian commutes with constant real scaling. -/
theorem roughLap_tensor_smul {q : ℕ} (g : SmoothRiemannianMetric I M) (c : ℝ)
    (A : Tensor0SField (I := I) (M := M) ∞ q) :
    roughLap0SField g (c • A) = c • roughLap0SField g A := by
  simp only [roughLap0SField, covDiv0SField, metricNabla0S_smul,
    metricTraceFirstTwoField_smul]

/-- The Levi-Civita covariant derivative of its own metric vanishes. -/
theorem metricNabla_metric [I.Boundaryless] (g : SmoothRiemannianMetric I M) :
    metricNabla0S g (metricTensorField g) = 0 := by
  apply DFunLike.ext
  intro x
  apply tensor0SSpace_ext 3 x
  intro slots
  obtain ⟨X,hX⟩ := ContMDiffSection.exists_eq_at (I := I) (F := E)
    (V := (TangentSpace I : M → Type _)) (n := (⊤ : ℕ∞)) x (slots 0)
  have he := (metricNabla0S_realizes g (metricTensorField g)) X x (Fin.tail slots)
  have hz := nabla_metric_zero (metricCov g) g (LeviCivita_isMetricCompatible g) X x
  change nabla0SFun 2 (LeviCivita g) X (metricTensorField g) x = 0 at hz
  rw [hX, Fin.cons_self_tail] at he
  rw [hz] at he
  exact he

/-- The actual metric covariant derivative annihilates the zero tensor field. -/
theorem metricNabla_tensor_zero {q : ℕ} (g : SmoothRiemannianMetric I M) :
    metricNabla0S g (0 : Tensor0SField (I := I) (M := M) ∞ q) = 0 := by
  simpa only [zero_smul] using metricNabla0S_smul g 0 (0 : Tensor0SField (I := I) (M := M) ∞ q)

/-- The actual rough Levi-Civita Laplacian annihilates its metric. -/
theorem roughLap_metric [I.Boundaryless] (g : SmoothRiemannianMetric I M) :
    roughLap0SField g (metricTensorField g) = 0 := by
  rw [roughLap0SField, metricNabla_metric, covDiv0SField, metricNabla_tensor_zero,
    traceFirstTwo_zero]

end RicciFlow.Geometry.Operator
