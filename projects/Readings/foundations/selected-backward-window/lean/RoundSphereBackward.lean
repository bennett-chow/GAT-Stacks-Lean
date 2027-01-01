import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.RoundSphereShrinkFlow
import DifferentialGeometry.Geometry.Flow.RicciFlow.Soliton.Sphere
import DifferentialGeometry.Geometry.Metric.Distance.Ball
import DifferentialGeometry.Geometry.Curvature.OperatorScaling

/-!
# A material ball and an ambient ball on the shrinking round three-sphere
The native shrinker has scalar curvature 3/2 at time zero. At any earlier
time the material ball stays fixed as a set, while the numerical radius
needed to describe that set grows by the square root of the metric factor.
-/

set_option autoImplicit false
noncomputable section

open Set DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open scoped Manifold ContDiff Topology

namespace RicciFlow.Book.SmoothWindow

private instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩

/-- Exact metric of the actual ancient flow on the round sphere for t ≤ 0. -/
theorem backward_sphere_metric {t : ℝ} (ht : t ≤ 0) :
    roundSphereShrinkFlow.S.base.metric t =
      scaleMetric (1 - t) (by linarith) roundSphereShrinkFlowMetric := by
  let _ : ConnectedSpace RoundSphereShrinkSpace := Subtype.connectedSpace
    (isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank
      (show 1 < Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) by simp)) 0 zero_le_one)
  have hdom : t ∈ Soliton.canonicalTimeDomain 1 := by
    rw [Soliton.mem_canonicalTimeDomain_iff]
    simpa only [one_mul] using (show 0 < 1 - t by linarith)
  change Soliton.canonicalMetricFamily roundSphereShrinkFlowMetric roundSphereShrinkFlowPotential
    1 _ _ t = _
  rw [Soliton.canonicalMetricFamily_eq _ _ _ _ _ hdom]
  exact Soliton.canonicalMetric_roundSphere (A := EuclideanSpace ℝ (Fin 4))
    (n := 3) (by decide) hdom

/-- The scalar and the radius of a ball enclosing the same material points. -/
theorem backward_sphere_scalar_and_ball {t : ℝ} (ht : t ≤ 0) (x : RoundSphereShrinkSpace)
    (r : ℝ) :
    roundSphereShrinkFlow.S.scalar t x = (3 / 2) / (1 - t) ∧
      riemannianBallOf (roundSphereShrinkFlow.S.base.metric t) x (Real.sqrt (1 - t) * r) =
        riemannianBallOf (roundSphereShrinkFlow.S.base.metric 0) x r := by
  have hg := backward_sphere_metric ht
  constructor
  · change metricScalarAt (roundSphereShrinkFlow.S.base.metric t) x = _
    rw [hg, metricScalarAt_scaleMetric]
    have base := roundSphereShrinkFlow_scalar_zero x
    change metricScalarAt (roundSphereShrinkFlow.S.base.metric 0) x = (3 / 2 : ℝ) at base
    rw [roundSphereShrinkFlow_metric_zero] at base
    rw [base]
    ring
  · rw [hg, roundSphereShrinkFlow_metric_zero, riemannianBallOf_scaleMetric]

/-- At physical time −1 the scalar is 3/4 and the same material ball has
earlier radius √2 r. A ball of fixed numerical radius r instead shrinks
in the reference coordinates by the reciprocal factor. -/
theorem one_unit_back_on_sphere (x : RoundSphereShrinkSpace) (r : ℝ) :
    roundSphereShrinkFlow.S.scalar (-1) x = 3 / 4 ∧
      riemannianBallOf (roundSphereShrinkFlow.S.base.metric (-1)) x r =
        riemannianBallOf (roundSphereShrinkFlow.S.base.metric 0) x (r / Real.sqrt 2) := by
  have h := backward_sphere_scalar_and_ball (t := -1) (by norm_num) x (r / Real.sqrt 2)
  rw [show (1 - (-1) : ℝ) = 2 by norm_num] at h
  have hrad : Real.sqrt 2 * (r / Real.sqrt 2) = r := by
    field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]
  exact ⟨by linarith only [h.1], by simpa only [hrad] using h.2⟩

end RicciFlow.Book.SmoothWindow
