/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.OrbifoldExterior.ConditionalEnd
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.MarkedSpatialInput

/-! # The spherical-end theorem reduced to original spatial convergence

One whole round cylinder with a smooth marking controls the global topology. Local
Gram jets at every physically escaping regular sequence control the curvature
and potential. Both input families involve only the metric on the original
regular manifold, before the soliton and link scales are normalized.
-/
noncomputable section
open Filter Set Manifold Bundle
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.CheegerGromovCompactness BryantBlueprint
namespace BryantOrbifold
universe u
variable {X : Type u} [MetricSpace X] {A : Atlas X} {g : RiemannianMetric A} {f : SmoothFunction A}

/-- The full orbifold end contract from scalar-radius charts along every
physically escaping regular sequence and one cofinally based smooth whole-link
sequence. All chart convergence hypotheses concern the original metric. -/
def SphericalEndInput.ofSpatialCylinderLimits
    (hlocal : CylindricalModel g f → HasSubsequentialScalarCylinderCharts g.regularMetric
      (comap (Subtype.val : A.regularOpen → X) (cocompact X)) id)
    (hmarked : CylindricalModel g f → Nonempty (MarkedRoundCylinderSequence g.regularMetric
      (comap (Subtype.val : A.regularOpen → X) (cocompact X)))) : SphericalEndInput g f := by
  apply SphericalEndInput.ofTransverseNecksAndScalarCylinderCharts hlocal
  intro H
  let : ConnectedSpace X := H.connected
  let : NoncompactSpace X := H.noncompact
  let : CompleteSpace X := H.complete
  let : ProperSpace X := properSpace_of_complete_chain_metric H.length
  let : LocallyCompactSpace A.regularOpen := ChartedSpace.locallyCompactSpace V _
  obtain ⟨hR,hΔ,hRic,_⟩ := H.curvature_and_regularity_of_regular_spatial_charts (hlocal H)
  obtain ⟨hpos,hco,a,ha,hE,_⟩ := raw_and_scalar_leading_of_cylindrical_curvature H.steady hR hΔ hRic
  obtain ⟨p,hp⟩ := f.continuous.exists_forall_le hco
  have he (z : A.regularOpen) : hamiltonEnergy g.regularMetric f.regularPotential z = a := by
    change metricScalarAt g.regularMetric z + normGradSqFun g.regularMetric f.regularPotential z = a
    rw [g.regularScalar,← RiemannianMetric.regularEnergy]
    exact hE z.val
  have hs : PositiveSolitonChart (scaleMetric a ha g.regularMetric)
      (f.regularPotential - ContMDiffMap.const (f p)) := by
    refine ⟨⟨steady_scale_shift (RiemannianMetric.steady_regular_of_lifts H.steady) (f p) ha,
      fun z => ?_⟩, fun z => sub_nonneg.mpr (hp z.val),fun z => ?_⟩
    · change hamiltonEnergy _ _ z = 1
      rw [hamiltonEnergy_scale_shift,he,inv_mul_cancel₀ ha.ne']
    · rw [metricScalarAt_scaleMetric,g.regularScalar]
      exact mul_pos (inv_pos.mpr ha) (hpos z.val)
  exact (hmarked H).some.cofinal_necks_of_normalization hs (hco.comp tendsto_comap)

end BryantOrbifold
