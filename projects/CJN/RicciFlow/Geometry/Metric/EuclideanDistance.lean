/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import DifferentialGeometry.Geometry.Metric.Euclidean
import DifferentialGeometry.Geometry.Measure.Area.ManifoldEuclidean
import DifferentialGeometry.Geometry.Metric.Distance.Topology
import DifferentialGeometry.Geometry.Metric.Distance.Ball

/-! The intrinsic distance of the standard smooth Euclidean metric is its
original norm distance, including equality of the associated metric structures. -/

noncomputable section
open scoped Manifold

namespace DifferentialGeometry
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]


theorem riemannianEDistOf_euclideanMetric (x y : E) :
    riemannianEDistOf (euclideanMetric (E := E)) x y = edist x y :=
  Geometry.riemannianEDistOf_standardEuclideanMetric x y

theorem euclideanMetric_toPseudoMetricSpace :
    (euclideanMetric (E := E)).toPseudoMetricSpace = (inferInstance : PseudoMetricSpace E) := by
  apply PseudoMetricSpace.ext
  ext x y
  change (riemannianEDistOf (euclideanMetric (E := E)) x y).toReal = dist x y
  rw [riemannianEDistOf_euclideanMetric, edist_dist, ENNReal.toReal_ofReal dist_nonneg]

theorem riemannianBallOf_euclideanMetric (x : E) {r : ℝ} (hr : 0 < r) :
    riemannianBallOf (euclideanMetric (E := E)) x r = Metric.ball x r := by
  ext y
  simp only [riemannianBallOf, Set.mem_ofPred_eq, Metric.mem_ball]
  rw [riemannianEDistOf_euclideanMetric, edist_dist,
    ENNReal.ofReal_lt_ofReal_iff hr, dist_comm]

end DifferentialGeometry
