/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Metric.Distance.Ball
import DifferentialGeometry.Geometry.Metric.Distance.Finiteness

/-! # Comparing intrinsic balls at different centers -/

set_option autoImplicit false
noncomputable section
open Set Manifold
open scoped Topology ContDiff Manifold

namespace DifferentialGeometry
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [PreconnectedSpace M]

/-- Changing the center enlarges the radius by the distance between centers. -/
theorem riemannianBallOf_subset_add_distance
    (g : SmoothRiemannianMetric I M) (p o : M) (r : ℝ) :
    riemannianBallOf g p r ⊆
      riemannianBallOf g o (r + (riemannianEDistOf g o p).toReal) := by
  intro x hx
  apply (ENNReal.lt_ofReal_iff_toReal_lt (riemannianEDistOf_ne_top g o x)).mpr
  have hpx := (ENNReal.lt_ofReal_iff_toReal_lt (riemannianEDistOf_ne_top g p x)).mp hx
  have htri := riemannianEDistOf_toReal_triangle g o p x
    (riemannianEDistOf_ne_top g o p) (riemannianEDistOf_ne_top g p x)
  linarith

end DifferentialGeometry
