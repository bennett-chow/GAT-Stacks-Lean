/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Metric.Distance.Ball

/-! # Actual metric ball containment under a change of center -/
set_option autoImplicit false
open Set DifferentialGeometry
open scoped Manifold ContDiff ENNReal
namespace RicciFlow.Geometry.Metric
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The actual intrinsic triangle inequality contains a ball about a nearby
center in the ball with the sum of the two radii. -/
theorem ball_subset_of_center_mem (g : SmoothRiemannianMetric I M)
    (p x : M) {L r : ℝ} (hL : 0 ≤ L) (hr : 0 ≤ r)
    (hx : x ∈ riemannianBallOf g p L) :
    riemannianBallOf g x r ⊆ riemannianBallOf g p (L + r) := by
  intro y hy
  change riemannianEDistOf g p y < ENNReal.ofReal (L + r)
  rw [ENNReal.ofReal_add hL hr]
  exact (riemannianEDistOf_triangle g p x y).trans_lt (ENNReal.add_lt_add hx hy)

end RicciFlow.Geometry.Metric
