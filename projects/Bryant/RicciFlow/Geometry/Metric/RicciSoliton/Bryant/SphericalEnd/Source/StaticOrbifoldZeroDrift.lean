/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.StaticOrbifoldRegularSource
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.StaticOrbifoldScalarLower
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.StaticRicciFlatExclusion

/-! # Eliminating the nonconstant affine potential on a Ricci-flat orbifold source -/
noncomputable section
open Set Filter Manifold Bundle
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open BryantBlueprint
namespace BryantOrbifold
variable {X : Type*} [MetricSpace X] {A : Atlas X} {g : RiemannianMetric A} {f : SmoothFunction A}

/-- In the nonpositive-scalar branch the isotropy is nontrivial somewhere, the
Ricci tensor vanishes on every full ball, and the whole lifted potential has zero gradient. -/
theorem CylindricalModel.positive_scalar_or_singular_static (H : CylindricalModel g f) :
    (∀ p, 0 < g.scalar p) ∨ ((∃ p, ¬ A.Regular p) ∧
      (∀ p (z : (A.chart p).Domain), metricRicciAt (g.lift p) z = 0) ∧
      ∀ p (z : (A.chart p).Domain), gradFun (g.lift p) (f.lift p) z = 0) := by
  let _ := H.connected
  let _ : SecondCountableTopology X := H.limits.secondCountable
  obtain hp | hR := H.positive_scalar_or_ricciFlat
  · exact Or.inl hp
  have hzero (p : X) : g.scalar p = 0 := by
    apply metricScalarAt_eq_zero_of_ricciTensor_eq_zero (g.lift p) (A.chart p).origin
    intro v w
    rw [← metricRicciAt_apply_eq_ricciTensor,hR]
    rfl
  have hsing : ∃ p, ¬ A.Regular p := by
    by_contra! h
    obtain ⟨x⟩ := (inferInstance : Nonempty X)
    let y : A.regularOpen := ⟨x,h x⟩
    let _ : LocallyCompactSpace A.regularOpen := ChartedSpace.locallyCompactSpace V _
    have hh := (H.smoothModel_of_all_regular h).scalar_pos_of_cylindrical_tangent y
    rw [g.regularScalar,hzero] at hh
    exact lt_irrefl _ hh
  obtain ⟨o,ho⟩ := hsing
  refine Or.inr ⟨⟨o,ho⟩,hR,fun p z => ?_⟩
  obtain ⟨C,hC⟩ := constant_hamilton_energy H.steady
  have hoE : g.energy f o = 0 := by
    have h := (g.gradient f).lift_eq_zero_at_singular o ho
    change gradFun (g.lift o) (f.lift o) (A.chart o).origin = 0 at h
    change (g.lift o).inner _ (gradFun _ _ _) (gradFun _ _ _) = 0
    rw [h,map_zero]
  have hC0 : C = 0 := by simpa only [hzero, hoE,add_zero] using (hC o).symm
  have he : g.energy f ((A.chart p).project z) = 0 := by
    simpa only [hzero,zero_add,hC0] using hC ((A.chart p).project z)
  by_contra hn
  exact ((g.lift p).pos z _ hn).ne' ((g.energy_project f p z).symm.trans he)

end BryantOrbifold
