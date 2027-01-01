/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.StaticOrbifoldZeroDrift
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.StaticOrbifoldDomination

/-! # Scalar positivity on the original complete isolated-orbifold cylindrical model -/
open Set Filter MeasureTheory Bamler MetricFlow Manifold
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator BryantBlueprint BryantBlueprint.SphericalEnd
noncomputable section
namespace BryantOrbifold
universe u
variable {X : Type u} [MetricSpace X] {A : Atlas X} {g : RiemannianMetric A} {f : SmoothFunction A}

private theorem tangent_restrict_eq {J K : Set ℝ} (F : MetricFlow.{u} J)
    (h : K ⊆ J) (h' : J ⊆ K) (t : K) (q : (F.restrict h).Slice t)
    (Q : MetricFlowPair.{u} (Iic (0 : ℝ))) :
    (F.restrict h).IsTangentFlowAtInfinity t q Q ↔
      F.IsTangentFlowAtInfinity ⟨t,h t.2⟩ q Q := by
  obtain rfl := Subset.antisymm h h'
  exact Iff.rfl

/-- The geometrically spherical tangent excludes a static Ricci-flat orbifold,
even if one of its regular time-slices contains isolated orbifold points. -/
theorem CylindricalModel.false_of_ricciFlat_of_zero_gradient (H : CylindricalModel g f)
    (hRic : ∀ o (z : (A.chart o).Domain), metricRicciAt (g.lift o) z = 0)
    (hzero : ∀ o, gradFun (g.lift o) (f.lift o) (A.chart o).origin = 0) : False := by
  obtain ⟨P,_,⟨s,q,Q,hT,hQ⟩,h,e,he⟩ := H.limits
  let t : Iio (0 : ℝ) := ⟨s,P.subset s.2⟩
  let p := (e t).symm q
  let _ : MeasurableSpace X := borel X
  let _ : BorelSpace X := ⟨rfl⟩
  have hd (r : Iio (0 : ℝ)) (x y : X) : edist (e r x) (e r y) = edist x y :=
    (he.distance r x y).trans (H.length x y).symm
  have hdom := H.physicalHeatDepthDomination_of_singular_static e he hRic hzero t p
  apply not_round_tangentAtInfinity_of_physical_heat_domination e t p hd hdom hQ
  change (P.flow.restrict h).IsTangentFlowAtInfinity t ((e t) ((e t).symm q)) Q
  have hq : e t ((e t).symm q) = q := (e t).apply_symm_apply q
  exact (congrArg (fun x : (P.flow.restrict h).Slice t =>
    (P.flow.restrict h).IsTangentFlowAtInfinity t x Q) hq).mpr
    ((tangent_restrict_eq P.flow h P.subset t q Q).mpr
      (MetricFlowPair.isTangentFlowAtInfinity_iff.mp hT))

/-- Every raw isolated-orbifold steady singularity model with a geometrically
unquotiented round cylindrical tangent has strictly positive scalar curvature at every
point, including every singular center. No curvature inequality or smooth convergence
hypothesis is present. -/
theorem CylindricalModel.scalar_pos_of_cylindrical_tangent (H : CylindricalModel g f) (x : X) :
    0 < g.scalar x := by
  obtain h | ⟨_,hRic,hzero⟩ := H.positive_scalar_or_singular_static
  · exact h x
  exact (H.false_of_ricciFlat_of_zero_gradient hRic (fun o => hzero o _)).elim

/-- The Hamilton normalization constant on the original orbifold is strictly positive. -/
theorem CylindricalModel.exists_positive_hamiltonEnergy (H : CylindricalModel g f) :
    ∃ C > 0, ∀ x, g.scalar x + g.energy f x = C := by
  let _ := H.connected
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  obtain ⟨C,hC⟩ := constant_hamilton_energy H.steady
  exact ⟨C,(hC x) ▸ add_pos_of_pos_of_nonneg (H.scalar_pos_of_cylindrical_tangent x)
    (normGradSqFun_nonneg (g.lift x) (f.lift x) _),hC⟩

end BryantOrbifold
