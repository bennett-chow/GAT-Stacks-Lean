/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Operator.CovariantTensor

/-! Linearity of the actual rough Laplacian on smooth covariant tensors. -/

noncomputable section
open DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor.RSTensor
open scoped Manifold ContDiff

namespace RicciFlow.Geometry.Operator

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- The rough covariant Laplacian is additive on actual smooth tensors. -/
theorem roughLap0SField_add (g : SmoothRiemannianMetric I M) {s : ℕ}
    (A B : Tensor0SField (I := I) (M := M) ∞ s) :
    roughLap0SField g (A + B) = roughLap0SField g A + roughLap0SField g B := by
  simp only [roughLap0SField, covDiv0SField, metricNabla0S_add, metricTraceFirstTwoField_add]

/-- Constant real scaling commutes with the actual rough covariant Laplacian. -/
theorem roughLap0SField_smul (g : SmoothRiemannianMetric I M) {s : ℕ}
    (c : ℝ) (A : Tensor0SField (I := I) (M := M) ∞ s) :
    roughLap0SField g (c • A) = c • roughLap0SField g A := by
  simp only [roughLap0SField, covDiv0SField, metricNabla0S_smul, metricTraceFirstTwoField_smul]

end RicciFlow.Geometry.Operator
