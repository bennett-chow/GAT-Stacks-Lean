/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Metric.BallRadius
import DifferentialGeometry.Geometry.Metric.Distance.Topology
import DifferentialGeometry.Geometry.Metric.Distance.Ball
import Mathlib.Geometry.Manifold.Metrizable

/-! Ball-containment radius bounds for the canonical Riemannian distance. -/

noncomputable section
open Manifold Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Riemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]

/-- A ball contained in a proper Riemannian radius-R ball has radius at most
2R. This uses connectedness and the actual intrinsic metric, not completeness. -/
theorem radius_le_two_mul_of_riemannianBall_subset
    (g : SmoothRiemannianMetric I M) {p x : M} {r R : ℝ} (hR : 0 ≤ R)
    (hproper : riemannianBallOf g p R ≠ univ)
    (hsub : riemannianBallOf g x r ⊆ riemannianBallOf g p R) : r ≤ 2 * R := by
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  have hball (y : M) (s : ℝ) : riemannianBallOf g y s = _root_.Metric.ball y s := by
    ext z
    change edist y z < ENNReal.ofReal s ↔ dist z y < s
    rw [edist_lt_ofReal, dist_comm]
  rw [hball] at hproper
  simp_rw [hball] at hsub
  exact _root_.Metric.radius_le_two_mul_of_ball_subset hR hproper hsub

end DifferentialGeometry.Geometry.Riemannian
