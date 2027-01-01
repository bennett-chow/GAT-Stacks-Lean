/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.OrbifoldExterior.FullRegularSource
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.OrbifoldRoundSourceRegularity

/-! # Reduction of the unquotiented spherical-end theorem to its smooth case -/
noncomputable section
open Set Manifold DifferentialGeometry BryantBlueprint
open scoped Manifold ContDiff
universe u
namespace BryantOrbifold
variable {X : Type u} [MetricSpace X] {A : Atlas X} {g : RiemannianMetric A} {f : SmoothFunction A}

/-- The smooth spherical-end theorem applied to the full regular manifold suffices for
the original orbifold version. The entropy inequality removes all local isotropy. -/
theorem CylindricalModel.sphericalEnd_of_smooth_case (H : CylindricalModel g f)
    (hs : ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace V M] [IsManifold model ∞ M]
      [T3Space M] [SigmaCompactSpace M] (h : SmoothRiemannianMetric model M)
      (b : C^∞⟮model, M; ℝ⟯), SmoothCylindricalModel h b → Nonempty (SmoothSphericalEndInput h b)) :
    Nonempty (SphericalEndInput g f) := by
  let : CompleteSpace X := H.complete
  let : ProperSpace X := properSpace_of_complete_chain_metric H.length
  let : LocallyCompactSpace A.regularOpen := ChartedSpace.locallyCompactSpace V _
  have H' := H.smoothModel_of_all_regular H.all_regular_of_round_tangent
  obtain ⟨G⟩ := hs A.regularOpen g.regularMetric f.regularPotential H'
  exact ⟨.ofSmoothRegularLocus (fun h => h.all_regular_of_round_tangent) G⟩

end BryantOrbifold
