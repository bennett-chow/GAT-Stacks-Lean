/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.OrbifoldDistance.ScalarContact
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.OrbifoldDistance.ScalarCutoffExhaustion
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.OrbifoldDistance.WeightedSupport
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.OrbifoldDistance.UnderlyingSegments
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.OrbifoldExterior.RegularInfinity
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.OrbifoldExterior.RegularEnergy

/-!
# Scalar nonnegativity on the original steady orbifold

The singular points have zero gradient by isolated isotropy, hence scalar equal
to the Hamilton constant. A negative radial-cutoff minimum must be regular.
The cutoff minimum also bounds the scalar below along the entire minimizing lens
from the regular pole, so comparing distance requires no a priori curvature bound.
-/
noncomputable section
open Set Filter Metric Bundle Manifold
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection BryantBlueprint.SphericalEnd
namespace BryantOrbifold
variable {X : Type*} [MetricSpace X] {A : Atlas X} {g : RiemannianMetric A} {f : SmoothFunction A}

/-- A complete steady singularity model with a positive regular scalar value
has nonnegative scalar everywhere, including at every isolated singularity. -/
theorem CylindricalModel.scalar_nonneg_of_positive_regular_point (H : CylindricalModel g f)
    (o : A.regularOpen) (ho : 0 < g.scalar o.val) (p : X) : 0 ≤ g.scalar p := by
  let : ConnectedSpace X := H.connected
  let : CompleteSpace X := H.complete
  let : ProperSpace X := properSpace_of_complete_chain_metric H.length
  obtain ⟨E,hE⟩ := constant_hamilton_energy H.steady
  have he (y : A.regularOpen) : g.scalar y.val + normGradSqFun g.regularMetric
      f.regularPotential y = E := by rw [← RiemannianMetric.regularEnergy,hE]
  have hEp : 0 ≤ E := by
    rw [← he o]
    exact add_nonneg ho.le (metric_inner_self_nonneg _ _ _)
  have hs := RiemannianMetric.steady_regular_of_lifts H.steady
  apply scalar_nonneg_of_negative_cutoff_contacts g.scalar g.continuous_scalar o.val ho hEp _ p
  intro T x hT hx hmin
  let v : A.regularOpen := ⟨x,g.regular_of_energy_pos f (by linarith [hE x])⟩
  have hox : o ≠ v := fun h => by
    have hh : o.val = x := congrArg Subtype.val h
    rw [hh] at ho
    exact hx.not_ge ho.le
  let B := Real.sqrt (E-g.scalar x)
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hBsq : B ^ 2 = E-g.scalar x := Real.sq_sqrt (by linarith)
  obtain ⟨ρ,hr,hupper,hunit,_,hL⟩ := g.exists_weighted_distance_upper_support_on_ball
    H.length H.exists_arclength_segment f.regularPotential hs hB o v hox (by
      intro y hy
      have hl := scalar_le_on_contact_ball hT hx hmin y.val hy
      rw [hBsq]
      linarith [he y])
  have hm : IsLocalMin (fun y : A.regularOpen =>
      (T-ρ y)^2*metricScalarAt g.regularMetric y) v := by
    have hneg : ContinuousAt (fun y : A.regularOpen => g.scalar y.val) v :=
      (g.continuous_scalar.comp continuous_subtype_val).continuousAt
    have hnear : ∀ᶠ y : A.regularOpen in 𝓝 v, g.scalar y.val < 0 :=
      hneg.eventually_lt_const hx
    have hnear' : ∀ᶠ y in 𝓝 v, ρ y < T :=
      ρ.contMDiff.continuous.continuousAt.eventually_lt_const (hr ▸ hT)
    filter_upwards [hupper,hnear,hnear'] with y hd hn ht
    rw [g.regularScalar,g.regularScalar,hr]
    have hys : y.val ∈ closedBall o.val T := by
      rw [mem_closedBall,dist_comm]
      exact (hd.trans_lt ht).le
    have hpow := pow_le_pow_left₀ (sub_nonneg.mpr ht.le) (sub_le_sub_left hd T) 2
    exact (hmin hys).trans (mul_le_mul_of_nonpos_right hpow hn.le)
  have hD := (steadyHeatOperator_eq_weighted g.regularMetric f.regularPotential ρ v).symm.le.trans
    hL
  have h := steady_scalar_cutoff_contact g.regularMetric f.regularPotential hs ρ v
    (hr ▸ hT) hunit hD ((g.regularScalar v) ▸ hx) hm
  rwa [hr,g.regularScalar] at h

end BryantOrbifold
