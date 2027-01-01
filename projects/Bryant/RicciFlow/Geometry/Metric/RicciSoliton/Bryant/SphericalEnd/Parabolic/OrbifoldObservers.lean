/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Parabolic.PointedInitialCharts
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.OrbifoldRoundSourceRegularity

/-! # Pointed cylinder charts at the original orbifold observers -/
noncomputable section
open Set Function Filter Manifold DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open scoped Topology Manifold ContDiff
universe u
namespace BryantOrbifold
open BryantBlueprint BryantBlueprint.SphericalEnd
variable {X : Type u} [MetricSpace X] {A : Atlas X} {g : RiemannianMetric A} {f : SmoothFunction A}

/-- The unique regular lifts of the prescribed orbifold points escape with them,
and their intrinsic scalar product uses precisely the original orbifold scalar. -/
theorem CylindricalModel.regular_observer_limits (H : CylindricalModel g f)
    (q : ℕ → X) (r : ℕ → ℝ) (hq : Tendsto q atTop (cocompact X))
    (hsc : Tendsto (fun n => r n * g.scalar (q n)) atTop (𝓝 (3 / 2 : ℝ))) :
    let e := A.homeomorphOfAllRegular H.all_regular_of_round_tangent
    Tendsto (e.symm ∘ q) atTop (cocompact A.regularOpen) ∧
      Tendsto (fun n => r n * metricScalarAt g.regularMetric (e.symm (q n)))
        atTop (𝓝 (3 / 2 : ℝ)) := by
  let : CompleteSpace X := H.complete
  let : ProperSpace X := properSpace_of_complete_chain_metric H.length
  intro e
  refine ⟨e.symm.isClosedEmbedding.tendsto_cocompact.comp hq,?_⟩
  exact hsc.congr fun n => congrArg (r n * ·) (g.regularScalar (e.symm (q n))).symm

/-- Along the full original sequence, one chart per index sends the fixed
cylinder basepoint to the given orbifold observer and converges on all spatial windows. -/
theorem CylindricalModel.pointed_cylinder_windows (H : CylindricalModel g f)
    (q : ℕ → X) (r : ℕ → ℝ) (hq : Tendsto q atTop (cocompact X)) (hr : ∀ n, 0 < r n)
    (hsc : Tendsto (fun n => r n * g.scalar (q n)) atTop (𝓝 (3 / 2 : ℝ)))
    (α : RoundLink) :
    let e := A.homeomorphOfAllRegular H.all_regular_of_round_tangent
    ∃ D : PointedCylinderWindowLimit g.regularMetric (e.symm ∘ q) r α,
      ∀ n, e (D.chart n (α,0)) = q n := by
  let : CompleteSpace X := H.complete
  let : ProperSpace X := properSpace_of_complete_chain_metric H.length
  let : LocallyCompactSpace A.regularOpen := ChartedSpace.locallyCompactSpace V _
  intro e
  obtain ⟨hp,hscale⟩ := H.regular_observer_limits q r hq hsc
  obtain ⟨D⟩ := (H.smoothModel_of_all_regular H.all_regular_of_round_tangent).pointedCylinderWindows
    (e.symm ∘ q) r hp hr hscale α
  exact ⟨D,fun n => (congrArg e (D.pointed n)).trans (e.apply_symm_apply (q n))⟩

end BryantOrbifold
