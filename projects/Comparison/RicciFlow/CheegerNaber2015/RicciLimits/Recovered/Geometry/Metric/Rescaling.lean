/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.Geometry.Metric.PositiveRescaling
import DifferentialGeometry.Geometry.Metric.Distance.Topology
import DifferentialGeometry.Geometry.Metric.Comparison.DistanceScaling

/-! The canonical Riemannian pseudometric of a scaled tensor equals the scaled distance. -/

noncomputable section
namespace DifferentialGeometry.SmoothRiemannianMetric
open Bundle Manifold
open scoped Manifold ContDiff ENNReal
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RegularSpace M] [PreconnectedSpace M]

/-- Canonical metric rescaling agrees with the metric of the rescaled smooth tensor. -/
theorem toPseudoMetricSpace_scaleMetric (g : SmoothRiemannianMetric I M)
    (c : ℝ) (hc : 0 < c) :
    (scaleMetric c hc g).toPseudoMetricSpace =
      g.toPseudoMetricSpace.rescale (Real.sqrt c) (Real.sqrt_pos.mpr hc) := by
  apply PseudoMetricSpace.ext
  ext x y
  change (riemannianEDistOf (scaleMetric c hc g) x y).toReal =
    Real.sqrt c * (riemannianEDistOf g x y).toReal
  rw [edistOf_scale, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg c)]

/-- The metric of the tangent scaling r⁻²g is exactly the distance scaling r⁻¹d. -/
theorem toPseudoMetricSpace_tangent_scale (g : SmoothRiemannianMetric I M)
    (r : ℝ) (hr : 0 < r) :
    (scaleMetric ((r⁻¹) ^ 2) (sq_pos_of_pos (inv_pos.mpr hr)) g).toPseudoMetricSpace =
      g.toPseudoMetricSpace.rescale r⁻¹ (inv_pos.mpr hr) := by
  rw [toPseudoMetricSpace_scaleMetric]
  congr 1
  exact Real.sqrt_sq (inv_pos.mpr hr).le
end DifferentialGeometry.SmoothRiemannianMetric
