/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted treatment of the zero-dimensional flow.
-/
import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Stationary
import RicciFlow.Analysis.Complex.CanonicalRealTangentJ

/-! # The Ricci flow on a zero-dimensional complex manifold

Every tangent vector is zero. The metric is therefore unique and its
Ricci tensor vanishes, even before imposing connectedness.
-/

open Manifold DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff

namespace MMPCheck

attribute [local instance] ComplexManifold.realIsManifold

variable {F Y : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [Subsingleton F]
    [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ, F) ∞ Y]

local notation "II" => 𝓘(ℝ, F)

/-- The bilinear forms agree on every tangent pair. -/
theorem point_metric_unique (g h : SmoothRiemannianMetric II Y) : g = h := by
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  let : Subsingleton (TangentSpace II x) := inferInstanceAs (Subsingleton F)
  rw [Subsingleton.elim w 0, map_zero, map_zero]

/-- The constant path satisfies the Ricci-flow equation on every open
time interval, with any choice of distinguished interior time. -/
theorem point_stationary [FiniteDimensional ℂ F] [T2Space Y]
    (h : SmoothRiemannianMetric II Y) {a b τ : ℝ} (hτ : τ ∈ Set.Ioo a b) :
    IsSolutionOn (SolutionOn.const h (RealTimeInterval.openInterval a b τ hτ)) := by
  apply isSolutionOn_const_of_ricciTensor_eq_zero
  intro x v w
  let : Subsingleton (TangentSpace II x) := inferInstanceAs (Subsingleton F)
  rw [Subsingleton.elim w 0, map_zero]

end MMPCheck
