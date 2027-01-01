/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Geometry.Metric.PositiveRescaling
import DifferentialGeometry.Geometry.Metric.Distance.Topology
import DifferentialGeometry.Geometry.Metric.Distance.Ball
import Mathlib.Geometry.Manifold.Metrizable

/-! The native separated Riemannian distance in units of a given radius. -/
noncomputable section
open Set Metric Manifold
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry.SmoothRiemannianMetric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]

/-- Metric used when the length unit is t. Its topology is the smooth manifold topology. -/
@[reducible] def metricSpaceAtScale (g : SmoothRiemannianMetric I M) (t : ℝ) (ht : 0 < t) :
    MetricSpace M := by
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  exact (MetricSpace.ofT0PseudoMetricSpace M).rescale t⁻¹ (inv_pos.mpr ht)

theorem metricSpaceAtScale_dist (g : SmoothRiemannianMetric I M) {t : ℝ} (ht : 0 < t)
    (x y : M) : @dist _ (g.metricSpaceAtScale t ht).toDist x y =
      t⁻¹ * (riemannianEDistOf g x y).toReal := rfl

theorem metricSpaceAtScale_ball (g : SmoothRiemannianMetric I M) {t : ℝ} (ht : 0 < t)
    (o : M) (R : ℝ) : @ball _ (g.metricSpaceAtScale t ht).toPseudoMetricSpace o R =
      riemannianBallOf g o (t * R) := by
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  rw [show @ball _ (g.metricSpaceAtScale t ht).toPseudoMetricSpace o R = ball o (R / t⁻¹) from
    g.toPseudoMetricSpace.rescale_ball _ _ o R, div_inv_eq_mul, mul_comm R t]
  ext x
  change dist x o < t * R ↔ edist o x < ENNReal.ofReal (t * R)
  rw [edist_lt_ofReal, dist_comm]

end DifferentialGeometry.SmoothRiemannianMetric
