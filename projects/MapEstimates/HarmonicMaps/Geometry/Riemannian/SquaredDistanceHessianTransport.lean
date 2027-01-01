/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import DifferentialGeometry.Geometry.Comparison.DistanceHessianLocal
import DifferentialGeometry.Geometry.Metric.Distance.LocalBall


/-!
# Actual squared-distance Hessians under dominating local metric extensions

Metric agreement alone does not prevent a shorter path outside the agreement
region. Domination and the retained closed-ball buffer give actual distance
germs, which then transport the Hessian with its original metric pairing.

Source: Chapter4, `l:stationary:local_radial_hessian_error` in the complete
working V151 manuscript. This local estimate does not close Theorem 5.5.
-/
noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.Geometry.Riemannian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- A dominating metric agreeing near a retained closed ball has the same
actual squared-distance Hessian throughout the corresponding open ball. -/
theorem squaredDistance_hess_congr_metric
    (g g' : SmoothRiemannianMetric I M) {p x : M} {R : ℝ} {W : Set M}
    (hW : IsOpen W) (hball : riemannianClosedBallOf g p R ⊆ W)
    (heq : ∀ z ∈ W, g'.inner z = g.inner z)
    (hle : ∀ z (v : TangentSpace I z), g.inner z v v ≤ g'.inner z v v)
    (hx : x ∈ riemannianBallOf g p R) :
    hessFun g' (fun y => (1 / 2 : ℝ) * (riemannianEDistOf g' p y).toReal ^ 2) x =
      hessFun g (fun y => (1 / 2 : ℝ) * (riemannianEDistOf g p y).toReal ^ 2) x := by
  have hU : IsOpen (riemannianBallOf g p R) :=
    isOpen_lt (continuous_riemannianEDist g p) continuous_const
  have hpotential : (fun y => (1 / 2 : ℝ) * (riemannianEDistOf g' p y).toReal ^ 2) =ᶠ[𝓝 x]
      (fun y => (1 / 2 : ℝ) * (riemannianEDistOf g p y).toReal ^ 2) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    rw [riemannianEDistOf_eq_of_eqOn_ball g g' hball heq hle hy]
  rw [hessFun_congr g' hpotential]
  ext v w
  apply hessFun_apply_congr_metric g g' hW heq _ (hball ?_)
  change riemannianEDistOf g p x ≤ ENNReal.ofReal R
  exact le_of_lt hx

end DifferentialGeometry.Geometry.Riemannian
end
