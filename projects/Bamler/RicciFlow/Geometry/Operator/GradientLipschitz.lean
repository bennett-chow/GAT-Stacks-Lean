/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.ExponentialInformation
import DifferentialGeometry.Geometry.Metric.PointwiseInner.Bounds

/-!
# Actual differential bounds from metric gradient bounds
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Set Filter MeasureTheory Manifold
open scoped Topology Manifold ContDiff ENNReal NNReal
open DifferentialGeometry DifferentialGeometry.Geometry.Operator

namespace DifferentialGeometry.Geometry.Operator
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
/-- A metric gradient-square bound controls the actual differential in every direction. -/
theorem norm_mfderiv_le_of_gradient_sq_le (g : SmoothRiemannianMetric I M)
    (f : M → ℝ) (x : M) {C : ℝ≥0}
    (hC : g.inner x (gradientFun g f x) (gradientFun g f x) ≤ (C : ℝ) ^ 2)
    (v : TangentSpace I x) :
    ‖(show ℝ from mfderiv I 𝓘(ℝ, ℝ) f x v)‖ ≤ C * Real.sqrt (g.inner x v v) := by
  rw [Real.norm_eq_abs]
  change |mvfderiv (I := I) f x v| ≤ _
  rw [← inner_gradientFun]
  apply (g.abs_metric_inner_le_sqrt_metric_quadratic x (gradientFun g f x) v).trans
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  exact (Real.sqrt_le_sqrt hC).trans_eq (Real.sqrt_sq (NNReal.coe_nonneg C))
end DifferentialGeometry.Geometry.Operator
