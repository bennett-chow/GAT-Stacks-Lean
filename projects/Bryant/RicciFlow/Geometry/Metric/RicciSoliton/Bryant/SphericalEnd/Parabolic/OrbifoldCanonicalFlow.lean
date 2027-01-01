/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Parabolic.CanonicalWindow
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Parabolic.OrbifoldObservers

/-! # The rescaled canonical flow in the original orbifold distance and time gauge -/
noncomputable section
open Set Filter Manifold DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Topology Manifold ContDiff ENNReal
universe u
namespace BryantOrbifold
open BryantBlueprint BryantBlueprint.SphericalEnd
variable {X : Type u} [MetricSpace X] {A : Atlas X} {g : RiemannianMetric A} {f : SmoothFunction A}

/-- On the full regular carrier of the original orbifold, take the actual
soliton flow at time `r*t` and multiply its metric by `1/r`. -/
def CylindricalModel.pointedCanonicalRegularMetric (H : CylindricalModel g f) (r : ℝ)
    (hr : 0 < r) : ℝ → SmoothRiemannianMetric model A.regularOpen := by
  let : CompleteSpace X := H.complete
  let : ProperSpace X := properSpace_of_complete_chain_metric H.length
  let : LocallyCompactSpace A.regularOpen := ChartedSpace.locallyCompactSpace V _
  let S := H.smoothModel_of_all_regular H.all_regular_of_round_tangent
  let : ConnectedSpace A.regularOpen := S.connected
  exact pointedCanonicalMetric S.complete S.steady r hr

/-- At time zero the canonical family gives exactly the dilated original metric. -/
theorem CylindricalModel.pointedCanonicalRegularMetric_zero (H : CylindricalModel g f)
    (r : ℝ) (hr : 0 < r) :
    H.pointedCanonicalRegularMetric r hr 0 = scaleMetric r⁻¹ (inv_pos.mpr hr) g.regularMetric := by
  let : CompleteSpace X := H.complete
  let : ProperSpace X := properSpace_of_complete_chain_metric H.length
  let : LocallyCompactSpace A.regularOpen := ChartedSpace.locallyCompactSpace V _
  let S := H.smoothModel_of_all_regular H.all_regular_of_round_tangent
  let : ConnectedSpace A.regularOpen := S.connected
  exact pointedCanonicalMetric_zero S.complete S.steady r hr

/-- The metric distance at the marking equals the `r⁻¹ᐟ²` dilation of the
original orbifold distance, for every pair of original points. -/
theorem CylindricalModel.pointedCanonicalRegularMetric_zero_edist (H : CylindricalModel g f)
    (r : ℝ) (hr : 0 < r) (x y : X) :
    let e := A.homeomorphOfAllRegular H.all_regular_of_round_tangent
    riemannianEDistOf (H.pointedCanonicalRegularMetric r hr 0) (e.symm x) (e.symm y) =
      ENNReal.ofReal ((Real.sqrt r)⁻¹) * edist x y := by
  let : CompleteSpace X := H.complete
  let : ProperSpace X := properSpace_of_complete_chain_metric H.length
  intro e
  rw [H.pointedCanonicalRegularMetric_zero, edistOf_scale, Real.sqrt_inv,
    g.regularEDist_eq_ambient H.length H.exists_arclength_segment]
  rfl

/-- The steady soliton motion of the underlying original space, obtained by
transporting the canonical diffeomorphism through the full regular atlas. -/
def CylindricalModel.canonicalOrbifoldMotion (H : CylindricalModel g f) (t : ℝ) : X ≃ₜ X := by
  let : CompleteSpace X := H.complete
  let : ProperSpace X := properSpace_of_complete_chain_metric H.length
  let : LocallyCompactSpace A.regularOpen := ChartedSpace.locallyCompactSpace V _
  let S := H.smoothModel_of_all_regular H.all_regular_of_round_tangent
  let : ConnectedSpace A.regularOpen := S.connected
  let e := A.homeomorphOfAllRegular H.all_regular_of_round_tangent
  exact e.symm.trans ((canonicalFlowDiffeomorph g.regularMetric (-f.regularPotential) 0
    S.complete S.steady t).toHomeomorph.trans e)

/-- At every real rescaled time, the family computes the original ambient
distance between the two points flowed for the physical time `r*t`. -/
theorem CylindricalModel.pointedCanonicalRegularMetric_edist (H : CylindricalModel g f)
    (r : ℝ) (hr : 0 < r) (t : ℝ) (x y : X) :
    let e := A.homeomorphOfAllRegular H.all_regular_of_round_tangent
    riemannianEDistOf (H.pointedCanonicalRegularMetric r hr t) (e.symm x) (e.symm y) =
      ENNReal.ofReal ((Real.sqrt r)⁻¹) *
        edist (H.canonicalOrbifoldMotion (r*t) x) (H.canonicalOrbifoldMotion (r*t) y) := by
  let : CompleteSpace X := H.complete
  let : ProperSpace X := properSpace_of_complete_chain_metric H.length
  let : LocallyCompactSpace A.regularOpen := ChartedSpace.locallyCompactSpace V _
  let S := H.smoothModel_of_all_regular H.all_regular_of_round_tangent
  let : ConnectedSpace A.regularOpen := S.connected
  intro e
  change riemannianEDistOf (scaleMetric r⁻¹ (inv_pos.mpr hr)
    (canonicalMetricFamily g.regularMetric (-f.regularPotential) 0 S.complete S.steady (r*t)))
    (e.symm x) (e.symm y) = _
  rw [edistOf_scale, Real.sqrt_inv, steady_canonical_metric_pullback,
    riemannianEDistOf_pullbackMetricCross,
    g.regularEDist_eq_ambient H.length H.exists_arclength_segment]
  rfl

end BryantOrbifold
