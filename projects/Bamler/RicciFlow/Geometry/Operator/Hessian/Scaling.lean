/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.Hessian.Affine
import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Scaling

/-! # Intrinsic Hessian scaling for length-normalized coordinates -/

set_option autoImplicit false
noncomputable section
open Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.Coordinates
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Connection

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Constant metric scaling leaves the covariant Hessian unchanged. -/
theorem hessTensorAt_scaleMetric (g : SmoothRiemannianMetric I M) (f : M → ℝ)
    (x : M) {c : ℝ} (hc : 0 < c) :
    hessTensorAt (scaleMetric c hc g) f x = hessTensorAt g f x := by
  ext V
  have hV : vec2 (V 0) (V 1) = V := by
    ext i
    fin_cases i <;> simp [vec2]
  rw [← hV]
  simp only [hessTensorAt_apply, hessFun_scaleMetric]

/-- Scaling a coordinate in length and the metric in length squared
multiplies its Hessian norm squared by the inverse metric scale. -/
theorem normSq_hessTensorAt_scaleMetric_sqrt (g : SmoothRiemannianMetric I M)
    (f : M → ℝ) (x : M) {c : ℝ} (hc : 0 < c) :
    normSq0S (scaleMetric c hc g) x 2
      (hessTensorAt (scaleMetric c hc g) (fun y => Real.sqrt c * f y) x) =
      c⁻¹ * normSq0S g x 2 (hessTensorAt g f x) := by
  rw [hessTensorAt_scaleMetric, hessTensorAt_const_mul, normSq0S_scale,
    normSq0S_smul, Real.sq_sqrt hc.le]
  field_simp [hc.ne']

end DifferentialGeometry.Geometry.Connection
