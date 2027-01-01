/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Curvature.Metric.Scaling
import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Scaling

/-!
# Scaling of the actual full Riemann tensor norm

Covariant curvature scales once while its four inverse-metric contractions
scale four times. These formulas distinguish the norm from its square.
-/
set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff
namespace RicciFlow.Geometry.Curvature
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- Squared full curvature scales by the inverse square of the metric factor. -/
theorem rmNormSq_scaleMetric (g : SmoothRiemannianMetric I M) (c : ℝ) (hc : 0 < c)
    (x : M) :
    normSq0S (scaleMetric c hc g) x 4 (metricRm04At (scaleMetric c hc g) x) =
      c⁻¹ ^ 2 * normSq0S g x 4 (metricRm04At g x) := by
  have hRm : metricRm04At (scaleMetric c hc g) x = c • metricRm04At g x := by
    simpa only [metricRm04_apply] using metricRm_scale c hc g x
  rw [hRm, normSq0S_scale, normSq0S_smul]
  field_simp

/-- The actual full curvature norm scales by the inverse metric factor. -/
theorem rmNorm_scaleMetric (g : SmoothRiemannianMetric I M) (c : ℝ) (hc : 0 < c)
    (x : M) :
    Real.sqrt (normSq0S (scaleMetric c hc g) x 4 (metricRm04At (scaleMetric c hc g) x)) =
      c⁻¹ * Real.sqrt (normSq0S g x 4 (metricRm04At g x)) := by
  rw [rmNormSq_scaleMetric, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.mpr hc.le)]

end RicciFlow.Geometry.Curvature
