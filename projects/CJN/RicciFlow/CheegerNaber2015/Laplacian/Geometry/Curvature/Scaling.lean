/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Manifold.Riemannian.Scaling
import DifferentialGeometry.Geometry.Curvature.Metric.Scaling
import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Scaling

/-!
# Scaling the actual Riemannian curvature norm

The metric, Levi–Civita curvature and tensor norm are the concrete constructions
of the pinned DifferentialGeometry library. Its smooth metric is an abbreviation
for Mathlib's `ContMDiffRiemannianMetric`. The first theorem identifies its scaling
operation with the arbitrary-regularity operation already provided here.
-/

open Bundle DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff

namespace DifferentialGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The upstream smooth scaling is the canonical scaling on smooth metrics. -/
theorem scaleMetric_eq_rescale (c : ℝ) (hc : 0 < c) (g : SmoothRiemannianMetric I M) :
    scaleMetric c hc g = g.rescale c hc := rfl

namespace Geometry.Curvature

variable [FiniteDimensional ℝ E] [CompleteSpace E] [T2Space M]

/-- The squared norm of actual Riemannian curvature scales by the inverse square. -/
theorem metricRm_normSq_scale (c : ℝ) (hc : 0 < c)
    (g : SmoothRiemannianMetric I M) (x : M) :
    normSq0S (scaleMetric c hc g) x 4 (metricRm04 (scaleMetric c hc g) x) =
      (c⁻¹) ^ 2 * normSq0S g x 4 (metricRm04 g x) := by
  rw [metricRm_scale, normSq0S_scale, normSq0S_smul]
  field_simp

/-- The norm of actual Riemannian curvature scales by the inverse factor. -/
theorem metricRm_norm_scale (c : ℝ) (hc : 0 < c)
    (g : SmoothRiemannianMetric I M) (x : M) :
    Real.sqrt (normSq0S (scaleMetric c hc g) x 4
      (metricRm04 (scaleMetric c hc g) x)) =
      c⁻¹ * Real.sqrt (normSq0S g x 4 (metricRm04 g x)) := by
  rw [metricRm_normSq_scale, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]

end Geometry.Curvature
end DifferentialGeometry
