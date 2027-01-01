/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import DifferentialGeometry.Geometry.Metric.Distance.Ball

/-! Center-dependent open and closed Riemannian ball inclusions, with explicit boundary buffers. -/

noncomputable section
open Set Manifold
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry.Geometry.Riemannian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Open balls remain nested with a non-strict center/radius budget. -/
theorem riemannianBallOf_subset_of_edist_add_radius_le
    (g : SmoothRiemannianMetric I M) {x y : M} {d r R : ℝ}
    (hd : 0 ≤ d) (hr : 0 ≤ r)
    (hxy : riemannianEDistOf g x y ≤ ENNReal.ofReal d) (hbudget : d + r ≤ R) :
    riemannianBallOf g x r ⊆ riemannianBallOf g y R := by
  have hyx : riemannianEDistOf g y x ≤ ENNReal.ofReal d := by
    simpa only [riemannianEDistOf_comm] using hxy
  intro z hz
  have ht := (riemannianEDistOf_triangle g y x z).trans_lt
    (ENNReal.add_lt_add_of_le_of_lt
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hyx) hyx hz)
  have ht' : riemannianEDistOf g y z < ENNReal.ofReal (d + r) := by
    simpa only [ENNReal.ofReal_add hd hr] using ht
  exact ht'.trans_le (ENNReal.ofReal_le_ofReal hbudget)

/-- A closed inner ball lies in the open outer ball when the center/radius
budget leaves a strict buffer. The strictness is not discarded at boundaries. -/
theorem riemannianClosedBallOf_subset_of_edist_add_radius_lt
    (g : SmoothRiemannianMetric I M) {x y : M} {d r R : ℝ}
    (hd : 0 ≤ d) (hr : 0 ≤ r)
    (hxy : riemannianEDistOf g x y ≤ ENNReal.ofReal d) (hbudget : d + r < R) :
    riemannianClosedBallOf g x r ⊆ riemannianBallOf g y R := by
  have hyx : riemannianEDistOf g y x ≤ ENNReal.ofReal d := by
    simpa only [riemannianEDistOf_comm] using hxy
  intro z hz
  have ht := (riemannianEDistOf_triangle g y x z).trans (add_le_add hyx hz)
  have ht' : riemannianEDistOf g y z ≤ ENNReal.ofReal (d + r) := by
    simpa only [ENNReal.ofReal_add hd hr] using ht
  exact ht'.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith : 0 < R)).mpr hbudget)

end DifferentialGeometry.Geometry.Riemannian
