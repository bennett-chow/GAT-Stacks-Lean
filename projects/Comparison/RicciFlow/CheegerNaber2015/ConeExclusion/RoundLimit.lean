/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.ConeExclusion.SurfaceLink
import RicciFlow.Geometry.Metric.Sphere.AngularDistance
import RicciFlow.Geometry.Metric.EuclideanCone.RoundProduct
import DifferentialGeometry.Geometry.Metric.PullbackCompleteness

/-! The smooth round link is round for its intrinsic distance, hence its split cone is Euclidean. -/

noncomputable section

open Metric Manifold
open scoped ContDiff Manifold ENNReal

namespace DifferentialGeometry.Geometry

variable {E H Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [MetricSpace Z] [ChartedSpace H Z] [IsManifold I ∞ Z] [CompactSpace Z] [ConnectedSpace Z]

local notation "E₃" => EuclideanSpace ℝ (Fin 3)
private local instance : Fact (Module.finrank ℝ E₃ = 2 + 1) := ⟨by simp⟩

/-- A compact connected surface link, with its intrinsic Riemannian distance and Ric = g,
has the angular metric of the unit sphere once the projective alternative is excluded. -/
theorem nonempty_angularSphere_isometry_of_ricci_eq_metric
    (g : SmoothRiemannianMetric I Z) (hdim : Module.finrank ℝ E = 2)
    (hRic : ∀ z : Z, ∀ v w : TangentSpace I z, Curvature.ricciTensor g z v w = g.inner z v w)
    (hcompat : ∀ x y : Z, edist x y = riemannianEDistOf g x y)
    (hbound : ¬ Nonempty (Z ≃ₜ Projectivization ℝ E₃)) :
    Nonempty (Z ≃ᵢ AngularSphere E₃) := by
  obtain ⟨e, he⟩ := exists_round_surface_isometry_of_not_projective g hdim hRic hbound
  let g₀ := roundMetric (E := E₃) (n := 2)
  have hp : Diffeomorph.pullbackMetricCross g₀ e = g := by
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    exact he x v w
  let a := e.toEquiv.trans AngularSphere.unitSphereHomeomorph.toEquiv
  refine ⟨{ toEquiv := a, isometry_toFun := ?_ }⟩
  intro x y
  rw [hcompat, ← hp, riemannianEDistOf_pullbackMetricCross]
  rw [edist_dist]
  change ENNReal.ofReal (InnerProductGeometry.angle (e x).val (e y).val) = _
  exact (riemannianEDistOf_roundMetric_eq_angle (by decide : 2 ≤ 2) (e x) (e y)).symm

/-- The Einstein surface classification and bordism obstruction give a pointed Euclidean
identification of the whole product cone, in the metric of the limit. -/
theorem exists_pointed_euclidean_isometry_of_surface_link (k : ℕ)
    (g : SmoothRiemannianMetric I Z) (hdim : Module.finrank ℝ E = 2)
    (hRic : ∀ z : Z, ∀ v w : TangentSpace I z, Curvature.ricciTensor g z v w = g.inner z v w)
    (hcompat : ∀ x y : Z, edist x y = riemannianEDistOf g x y)
    (hbound : ¬ Nonempty (Z ≃ₜ Projectivization ℝ E₃)) :
    ∃ e : SplitCone k Z ≃ᵢ EuclideanSpace ℝ (Fin (k + 3)), e SplitCone.vertex = 0 := by
  obtain ⟨e⟩ := nonempty_angularSphere_isometry_of_ricci_eq_metric g hdim hRic hcompat hbound
  exact ⟨SplitCone.isometryEquivEuclideanOfRound k 3 e,
    SplitCone.isometryEquivEuclideanOfRound_vertex k 3 e⟩

end DifferentialGeometry.Geometry
