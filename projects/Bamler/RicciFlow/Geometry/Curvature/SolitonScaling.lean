/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Curvature.Metric.Scaling
import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.Laplacian
import DifferentialGeometry.Geometry.Operator.HessianAlgebra
import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Scaling

/-! # Scaling the time-weighted shrinking-soliton tensor error -/

set_option autoImplicit false
noncomputable section
open DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.Coordinates
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Curvature

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Under simultaneous scaling of the metric and backward time, the
actual time-weighted squared shrinking-soliton defect acquires the inverse
metric scale. The time-change Jacobian will cancel this factor. This is
an intrinsic pointwise identity, with no flow, kernel, function regularity,
compactness or boundary assumptions; even zero backward time is allowed. -/
theorem weighted_soliton_defect_scaleMetric
    (g : SmoothRiemannianMetric I M) (f : M → ℝ) (x : M)
    {c : ℝ} (hc : 0 < c) (τ : ℝ) :
    (c * τ) * normSq0S (scaleMetric c hc g) x 2
      (metricRicciAt (scaleMetric c hc g) x + hessTensorAt (scaleMetric c hc g) f x -
        (1 / (2 * (c * τ))) • metricTensor0S (scaleMetric c hc g) x) =
      c⁻¹ * (τ * normSq0S g x 2
        (metricRicciAt g x + hessTensorAt g f x - (1 / (2 * τ)) • metricTensor0S g x)) := by
  have hhess : hessTensorAt (scaleMetric c hc g) f x = hessTensorAt g f x := by
    ext V
    have hV : vec2 (V 0) (V 1) = V := by
      ext i
      fin_cases i <;> simp [vec2]
    rw [← hV]
    simp only [hessTensorAt_apply, hessFun_scaleMetric]
  have hmetric : metricTensor0S (scaleMetric c hc g) x = c • metricTensor0S g x := by
    ext V
    simp only [metricTensor0S_apply, scaleMetric_inner, smul_apply, smul_eq_mul]
  have hcoef : (1 / (2 * (c * τ))) * c = 1 / (2 * τ) := by
    by_cases hτ : τ = 0
    · simp only [hτ, mul_zero, div_zero, zero_mul]
    · field_simp [hc.ne', hτ]
  rw [metricRicciAt_scaleMetric, hhess, hmetric, smul_smul, hcoef, normSq0S_scale]
  field_simp [hc.ne']

end DifferentialGeometry.Geometry.Curvature
