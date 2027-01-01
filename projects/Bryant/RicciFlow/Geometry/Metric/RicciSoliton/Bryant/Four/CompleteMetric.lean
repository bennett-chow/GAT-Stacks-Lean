/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Four.Existence
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Profile.ModelWitness
import RicciFlow.Geometry.Metric.RadialOriginPositive

/-! # The complete normalized four-dimensional Bryant soliton

The distance-coordinate solution defines a smooth metric on all of Euclidean
four-space. Its signed potential satisfies the convention `Ric + Hess F = 0`.
The sectional-curvature statement includes the origin and every plane of
positive Gram determinant. -/

noncomputable section
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
namespace BryantBlueprint

/-- Every normalized Bryant model has strictly positive actual sectional curvature. -/
theorem BryantModel.sectional_pos (m : BryantModel) (x u v : Euc 4)
    (hplane : 0 < m.metric.inner x u u * m.metric.inner x v v - (m.metric.inner x u v) ^ 2) :
    0 < sectionalCurvature m.metric x u v := by
  apply radialOriginMetric_sectional_pos m.A m.smoothA m.unitA (fun s _ => (m.positiveA s).ne')
    (by rw [m.warp_first_tip]; norm_num) _ x u v hplane
  intro r hr
  refine ⟨m.radial.warp_pos r hr, m.radial.warp_concave r hr, ?_⟩
  rw [abs_of_pos (m.radial.warp_slope_pos r hr)]
  exact m.radial.warp_slope_lt_one hr

/-- A reference fixed once for all smooth and orbifold rigidity statements. -/
def normalizedBryantModel : BryantModel :=
  Classical.choice exists_normalized_bryant

/-- The constructed metric on `ℝ⁴` is complete, steady, and positively curved,
with scalar one and potential zero at the tip and Hamilton constant one throughout.
The Euclidean radial coordinate
is its intrinsic distance from the tip. -/
theorem normalizedBryant_complete_positive_steady :
    let g := normalizedBryantModel.metric
    let F := -normalizedBryantModel.potential
    RiemannianMetricComplete g ∧ gradientRicciSoliton g F 0 ∧
    metricScalarAt g 0 = 1 ∧ F 0 = 0 ∧
    (∀ x : Euc 4, metricScalarAt g x + g.inner x (gradFun g F x) (gradFun g F x) = 1) ∧
    (∀ x u v : Euc 4, 0 < g.inner x u u * g.inner x v v - (g.inner x u v) ^ 2 →
      0 < sectionalCurvature g x u v) ∧
    ∀ x : Euc 4, riemannianEDistOf g 0 x = ENNReal.ofReal ‖x‖ := by
  let m := normalizedBryantModel
  refine ⟨radialOriginMetric_complete m.A m.smoothA m.unitA _, m.steady, m.tip_scalar, ?_,
    ?_, m.sectional_pos, radialOriginMetric_edist_origin m.A m.smoothA m.unitA _⟩
  · have hv : m.V 0 = 0 := by simpa only [zero_pow (by decide : 2 ≠ 0)]
      using m.radial.potential_tip
    change -(m.V (‖(0 : Euc 4)‖ ^ 2)) = 0
    simp [hv]
  · intro x
    change metricScalarAt m.metric x + m.metric.inner x
      (gradFun m.metric (fun y => -m.potential y) x)
      (gradFun m.metric (fun y => -m.potential y) x) = 1
    simpa only [Connection.gradFun_neg m.metric (m.potential.contMDiff.mdifferentiable (by simp) x),
      map_neg, neg_apply, neg_neg] using m.hamilton x

end BryantBlueprint
