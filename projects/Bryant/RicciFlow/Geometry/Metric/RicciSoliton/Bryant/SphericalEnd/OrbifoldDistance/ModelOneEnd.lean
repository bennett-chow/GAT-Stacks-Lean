/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.OrbifoldDistance.SteadyOneEnd
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.OrbifoldDistance.UnderlyingSegments
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.OrbifoldScalarExhaustion

/-! # One end of the original steady singularity model from spatial curvature ratios -/
noncomputable section
open Filter Set Manifold
open scoped Topology
namespace BryantOrbifold.CylindricalModel
variable {X : Type*} [MetricSpace X] {A : Atlas X} {g : RiemannianMetric A} {f : SmoothFunction A}

/-- Properness of the original outward potential alone forces the original
isolated orbifold singularity model to have one end. -/
theorem oneEnd_of_potential_exhaustion (H : CylindricalModel g f)
    (hf : Tendsto (f : X → ℝ) (cocompact X) atTop) :
    ∀ U ∈ cocompact X, ∃ W ∈ cocompact X, W ⊆ U ∧ IsPreconnected W := by
  let : ConnectedSpace X := H.connected
  let : CompleteSpace X := H.complete
  let : ProperSpace X := properSpace_of_complete_chain_metric H.length
  exact g.exists_preconnected_cocompact_of_steady_exhaustion H.length f
    (RiemannianMetric.steady_regular_of_lifts H.steady) hf

/-- Scalar decay and the intrinsic cylindrical Ricci and Laplacian ratios on
the actual model imply connectedness at infinity before normalization. -/
theorem oneEnd_of_cylindrical_curvature (H : CylindricalModel g f)
    (hR : Tendsto g.scalar (cocompact X) (𝓝 0))
    (hΔ : Tendsto (fun x => g.scalarLaplacian x / g.scalar x ^ 2) (cocompact X) (𝓝 0))
    (hRic : Tendsto (fun x => g.ricciNormSq x / g.scalar x ^ 2) (cocompact X) (𝓝 (1 / 3 : ℝ))) :
    ∀ U ∈ cocompact X, ∃ W ∈ cocompact X, W ⊆ U ∧ IsPreconnected W := by
  let : ConnectedSpace X := H.connected
  let : NoncompactSpace X := H.noncompact
  apply H.oneEnd_of_potential_exhaustion
  exact (raw_and_scalar_leading_of_cylindrical_curvature H.steady hR hΔ hRic).2.1

end BryantOrbifold.CylindricalModel
