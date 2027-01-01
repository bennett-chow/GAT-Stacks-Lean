/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Parabolic.OrbifoldCanonicalFlow
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Parabolic.SmoothSphericalFlow

/-! # Pointed smooth flow convergence at the original isolated-orbifold observers

The full regular carrier is canonically homeomorphic to the entire original
orbifold. Both the scalar used to select the dilations and the escaping points
belong to the original space. The charts realize joint smooth convergence on
each compact subinterval of `[0,1)` and each compact spatial test patch.
-/
noncomputable section
open Set Filter Function Manifold DifferentialGeometry
open DifferentialGeometry.Geometry
open scoped Topology Manifold ContDiff
universe u
namespace BryantOrbifold
open BryantBlueprint BryantBlueprint.SphericalEnd
variable {X : Type u} [MetricSpace X] {A : Atlas X} {g : RiemannianMetric A} {f : SmoothFunction A}

/-- The actual canonical orbifold blowdowns converge along the full escaping
sequence. A single time-independent chart at each original index gives the
standard shrinking cylinder and all its joint space-time derivatives. -/
theorem CylindricalModel.pointed_smooth_cylinder_limit (H : CylindricalModel g f)
    (q : ℕ → X) (hq : Tendsto q atTop (cocompact X)) (r : ℕ → ℝ) (hr : ∀ n, 0 < r n)
    (hsc : Tendsto (fun n => r n * g.scalar (q n)) atTop (𝓝 (3 / 2 : ℝ))) (α : RoundLink) :
    let e := A.homeomorphOfAllRegular H.all_regular_of_round_tangent
    HasPointedSmoothCylinderLimit (fun n => H.pointedCanonicalRegularMetric (r n) (hr n))
      (e.symm ∘ q) α := by
  let : CompleteSpace X := H.complete
  let : ProperSpace X := properSpace_of_complete_chain_metric H.length
  let : LocallyCompactSpace A.regularOpen := ChartedSpace.locallyCompactSpace V _
  intro e
  let S := H.smoothModel_of_all_regular H.all_regular_of_round_tangent
  obtain ⟨hp,hs⟩ := H.regular_observer_limits q r hq hsc
  exact S.pointed_smooth_cylinder_limit (e.symm ∘ q) hp r hr hs α

/-- The distance-to-infinity formulation uses the original orbifold distance
from any chosen original point. -/
theorem CylindricalModel.pointed_smooth_cylinder_limit_of_dist (H : CylindricalModel g f)
    (o : X) (q : ℕ → X) (hq : Tendsto (fun n => dist (q n) o) atTop atTop)
    (r : ℕ → ℝ) (hr : ∀ n, 0 < r n)
    (hsc : Tendsto (fun n => r n * g.scalar (q n)) atTop (𝓝 (3 / 2 : ℝ))) (α : RoundLink) :
    let e := A.homeomorphOfAllRegular H.all_regular_of_round_tangent
    HasPointedSmoothCylinderLimit (fun n => H.pointedCanonicalRegularMetric (r n) (hr n))
      (e.symm ∘ q) α :=
  H.pointed_smooth_cylinder_limit q (tendsto_cocompact_of_tendsto_dist_comp_atTop o hq) r hr hsc α

end BryantOrbifold
