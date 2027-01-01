/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Metric.Distance.Basic
import DifferentialGeometry.Geometry.Metric.Distance.Ball
import DifferentialGeometry.Geometry.Metric.Distance.Finiteness
import Mathlib.Tactic.Linarith

/-! # Actual reference-distance separation between two balls -/
noncomputable section
open Set DifferentialGeometry
open scoped Manifold ContDiff ENNReal
namespace RicciFlow.Geometry.Metric
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [PreconnectedSpace M]

/-- Points in two reference balls remain separated by the positive part of
the center distance minus the two radii. All distances are the actual finite
Riemannian extended distances converted to real numbers. -/
theorem ball_pair_distance_lower_bound
    (q : SmoothRiemannianMetric I M) (x y : M) {R S : ℝ}
    (hR : 0 ≤ R) (hS : 0 ≤ S) {z u : M}
    (hz : z ∈ riemannianBallOf q x R) (hu : u ∈ riemannianBallOf q y S) :
    max ((riemannianEDistOf q x y).toReal - R - S) 0 ≤
      (riemannianEDistOf q z u).toReal := by
  have hxz : (riemannianEDistOf q x z).toReal < R := by
    have h := ENNReal.toReal_lt_toReal (riemannianEDistOf_ne_top q x z)
      ENNReal.ofReal_ne_top |>.mpr hz
    simpa only [ENNReal.toReal_ofReal hR] using h
  have hyu : (riemannianEDistOf q y u).toReal < S := by
    have h := ENNReal.toReal_lt_toReal (riemannianEDistOf_ne_top q y u)
      ENNReal.ofReal_ne_top |>.mpr hu
    simpa only [ENNReal.toReal_ofReal hS] using h
  have h1 := riemannianEDistOf_toReal_triangle q x z y
    (riemannianEDistOf_ne_top q x z) (riemannianEDistOf_ne_top q z y)
  have h2 := riemannianEDistOf_toReal_triangle q z u y
    (riemannianEDistOf_ne_top q z u) (riemannianEDistOf_ne_top q u y)
  rw [riemannianEDistOf_comm q u y] at h2
  exact max_le (by linarith) ENNReal.toReal_nonneg

end RicciFlow.Geometry.Metric
