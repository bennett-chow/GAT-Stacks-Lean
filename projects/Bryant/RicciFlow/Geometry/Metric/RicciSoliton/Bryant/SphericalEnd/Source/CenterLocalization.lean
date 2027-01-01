/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.CenterObservation
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Neck.SteadyCollarSweep

/-!
# From marked heat-center limits to cylindrical limits everywhere at infinity

The overlap of the concentration balls and the steady distance barrier force the long
collars to cover the complement of a compact set. Compact parameter ranges sweep out
bounded physical sets. Thus an escaping spatial point can be recentered using a marked
limit along a sequence of times tending to infinity. The heat centers may jump.
-/

open Bundle Set Filter Metric Manifold Function Topology
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle BryantLaw
noncomputable section
namespace BryantBlueprint.MarkedCenterLimits
open SphericalEnd
local notation "I₄" => 𝓘(ℝ, Cart)
variable {M : Type*} [MetricSpace M] [ChartedSpace Cart M] [IsManifold I₄ ∞ M]
  [SigmaCompactSpace M] [ConnectedSpace M] [NoncompactSpace M] [LocallyPathConnectedSpace M]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable [RiemannianBundle (fun x : M ↦ TangentSpace I₄ x)] [IsRiemannianManifold I₄ M]
  [IsContinuousRiemannianBundle Cart (fun x : M ↦ TangentSpace I₄ x)] [CompleteSpace M]
  [ProperSpace M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}
  {z : ℝ → M} {c : ℝ → ℝ} {k : ℝ}


/-- Center-only convergence and local overlap of concentration balls imply original
scalar-normalized cylindrical charts at every spatially escaping sequence. -/
theorem charts_at_infinity_of_center_overlap (H : MarkedCenterLimits g z c k)
    (hg : IsMetricNorm (I := I₄) (M := M) g)
    (hball : ∀ x s, riemannianBallOf g x s = ball x s)
    (hs : gradientRicciSoliton g (-f) 0) {B : ℝ} (hB : 0 < B)
    (he : ∀ x, hamiltonEnergy g f x = B ^ 2) (hR : ∀ x, 0 < metricScalarAt g x)
    (hc : Continuous c) {a : ℝ}
    (hover : ∀ᶠ i in atTop, ∀ᶠ j in 𝓝 i,
      (ball (z i) (a / c i) ∩ ball (z j) (a / c j)).Nonempty) :
    HasSubsequentialScalarCylinderCharts g (cocompact M) id := by
  have hlocal := H.spatial_limits_of_ambient_collars id (fun x s => hball x s) hs he
    (metricScalarAt g) f (metricScalar_smooth g).continuous hR f.contMDiff.continuous
    (sq_pos_of_pos hB) (fun _ hx => scalar_eq_hamiltonConstant_of_localExtr g f he hx)
    (fun {x r L b η} N => by
      refine ⟨N.collar,N.openEmbedding,N.short.trans (hball _ _).subset,
        (hball _ _).symm.subset.trans N.capture,N.observed.trans (hball _ _).subset,
        N.scalar,N.level,?_⟩
      intro hsep
      exact compact_side_of_pinched_level_collar g hg f hs hB.le he (fun x => (hR x).le)
        N.collar N.openEmbedding hsep (by norm_num : (0 : ℝ) < 1 / 4) N.level N.side N.pinched)
    hc hover
  simpa only [comap_id] using hlocal

end BryantBlueprint.MarkedCenterLimits
