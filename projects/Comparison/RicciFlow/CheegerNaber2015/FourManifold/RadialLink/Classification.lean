import RicciFlow.CheegerNaber2015.FourManifold.RadialLink.Curvature

/-! Spherical space-form realization of a connected fixed-window unit link. -/
noncomputable section
open Manifold Set
open scoped Manifold ContDiff
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry Geometry.Riemannian Geometry.Curvature
local notation "V" => EuclideanSpace ℝ (Fin 4)
private local instance : Fact (Module.finrank ℝ V = 3 + 1) := ⟨by simp⟩
universe u
variable {Y : Type u} [MetricSpace Y] [ProperSpace Y] {b : Y}

/-- A connected marked unit sphere is globally Riemannian-isometric to a genuine round
three-dimensional space form, with the exact metric used in all radial shell charts. -/
theorem SmoothRadialRegion.exists_round_unitLink (S : SmoothRadialRegion b)
    [ConnectedSpace (radialUnitLink b)] :
    letI := S.linkAtlas; letI := S.linkManifold
    ∃ Q : RoundSphereQuotient.{0,u} V 3, ∃ e : radialUnitLink b ≃ₘ⟮𝓡 3, 𝓡 3⟯ Q.Q,
      Diffeomorph.pullbackMetricCross Q.gQuot e = S.linkMetric := by
  let := S.linkAtlas
  let := S.linkManifold
  obtain ⟨Q,e,h⟩ := PDE.RicciFlow.Perelman.KappaSolutions.exists_roundSphereQuotient_metric
    (I := 𝓡 3) (M := radialUnitLink b) inferInstance inferInstance inferInstance
    (by simp) S.linkMetric 1 zero_lt_one (fun x u v => by
      rw [one_mul,S.unitLink_curvature,S.linkMetric.symm x v u])
  refine ⟨Q,e,SmoothRiemannianMetric.ext_inner fun x u v => ?_⟩
  simpa only [Diffeomorph.pullbackMetricCross_inner,one_mul] using h x u v

end DifferentialGeometry.FourManifold
