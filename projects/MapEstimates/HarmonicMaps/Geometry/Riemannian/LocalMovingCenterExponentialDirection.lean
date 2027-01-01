/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import Mathlib.Analysis.Real.Pi.Bounds
import HarmonicMaps.Geometry.Riemannian.MetricExponentialParallel
import HarmonicMaps.Geometry.Riemannian.LocalMovingCenterGradient

/-! # Moving-center gradients compared with actual exponential directions

The same radial transport joins the two-gradient and Jacobi comparisons.
The error uses the actual metric and original finite-distance normal inverses.
-/
noncomputable section
open Set Bundle Manifold DifferentialGeometry
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open DifferentialGeometry.Geometry.Curvature Variation VolumeComparison CovariantDerivativeAlong
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The difference of the two distance gradients is within 46K²r³/15 of the
actual exponential-coordinate direction of the actual normal-inverse shift. -/
theorem exists_squaredDistance_grad_sub_exp_direction_le_of_framed_normal_balls
    (g : SmoothRiemannianMetric I M) (x y : M) {K R : ℝ} (hR : 0 < R)
    (hcompactx : IsCompact (riemannianClosedBallOf g x R))
    (hcompacty : IsCompact (riemannianClosedBallOf g y R))
    (hsmall : K ^ 2 * R ^ 2 ≤ 1 / 2)
    (hinjx : InjOn (framedExpMap g x) (Metric.ball (0 : E) R))
    (hinjy : InjOn (framedExpMap g y) (Metric.ball (0 : E) R))
    (hsecx : ∀ z ∈ riemannianBallOf g x R, ∀ v w : TangentSpace I z,
      LinearIndependent ℝ ![v, w] → |sectionalCurvature g z v w| ≤ K ^ 2)
    (hsecy : ∀ z ∈ riemannianBallOf g y R, ∀ v w : TangentSpace I z,
      LinearIndependent ℝ ![v, w] → |sectionalCurvature g z v w| ≤ K ^ 2)
    (q : M) {r : ℝ} (hwindow : 2 * r < R)
    (hxyfin : riemannianEDistOf g x y ≠ ⊤)
    (hxqfin : riemannianEDistOf g x q ≠ ⊤)
    (hxy : (riemannianEDistOf g x y).toReal ≤ r)
    (hxq : (riemannianEDistOf g x q).toReal ≤ r) :
    ∃ u v : TangentSpace I x,
      u ∈ expDomain g x ∧ expMap g x u = y ∧
      Real.sqrt (g.inner x u u) = (riemannianEDistOf g x y).toReal ∧
      v ∈ expDomain g x ∧ expMap g x v = q ∧
      Real.sqrt (g.inner x v v) = (riemannianEDistOf g x q).toReal ∧
      (let Yx := gradFun g (fun z => (1 / 2 : ℝ) * (riemannianEDistOf g x z).toReal ^ 2) q
       let Yy := gradFun g (fun z => (1 / 2 : ℝ) * (riemannianEDistOf g y z).toReal ^ 2) q
       let D : TangentSpace I q := show E from mfderiv 𝓘(ℝ, E) I
         (fun z : E => expMap g x (show TangentSpace I x from z)) (v : E) (u : E)
       let Z := Yx - Yy - D
       Real.sqrt (g.inner q Z Z) ≤ (46 / 15 : ℝ) * K ^ 2 * r ^ 3) := by
  have hs : K ^ 2 * R ^ 2 < (Real.pi / 2) ^ 2 := by
    nlinarith [Real.pi_gt_three]
  obtain ⟨u, v, hudom, huy, hulen, hvdom, hvq, hvlen, P, hP0, hPdiff, hPpar, _, hb⟩ :=
    exists_squaredDistance_grad_moving_center_comparison_of_framed_normal_balls
      g x y hR hcompactx hcompacty
      hs hinjx hinjy hsecx hsecy q hwindow hxyfin hxqfin hxy hxq
  have hr : 0 ≤ r := ENNReal.toReal_nonneg.trans hxy
  have hrR : r < R := lt_of_le_of_lt (by linarith : r ≤ 2 * r) hwindow
  have he := mfderiv_expMap_sub_parallel_le_of_sectional_bound g x hsmall hsecx
    v u hvdom (hvlen.trans_lt (hxq.trans_lt hrR)) P hPdiff hPpar hP0
  let D : E := mfderiv 𝓘(ℝ, E) I
    (fun z : E => expMap g x (show TangentSpace I x from z)) (v : E) (u : E)
  let Q : E := P 1
  let B : E := D - Q
  have he' : Real.sqrt (g.inner (expMap g x v) B B) ≤
      (2 / 5 : ℝ) * K ^ 2 * g.inner x v v * Real.sqrt (g.inner x u u) := he
  have hvnorm : g.inner x v v = (riemannianEDistOf g x q).toReal ^ 2 := by
    rw [← hvlen, Real.sq_sqrt (metric_inner_self_nonneg g x v)]
  rw [hvq, hvnorm, hulen] at he'
  have hprod : (riemannianEDistOf g x q).toReal ^ 2 *
      (riemannianEDistOf g x y).toReal ≤ r ^ 3 := by
    calc
      _ ≤ r ^ 2 * r := mul_le_mul
        ((sq_le_sq₀ ENNReal.toReal_nonneg hr).mpr hxq) hxy
        ENNReal.toReal_nonneg (sq_nonneg r)
      _ = _ := by ring
  have he'' : Real.sqrt (g.inner q B B) ≤ (2 / 5 : ℝ) * K ^ 2 * r ^ 3 :=
    he'.trans (by
      calc
        _ = ((2 / 5 : ℝ) * K ^ 2) *
            ((riemannianEDistOf g x q).toReal ^ 2 * (riemannianEDistOf g x y).toReal) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hprod (by positivity))
  let Yx := gradFun g (fun z => (1 / 2 : ℝ) * (riemannianEDistOf g x z).toReal ^ 2) q
  let Yy := gradFun g (fun z => (1 / 2 : ℝ) * (riemannianEDistOf g y z).toReal ^ 2) q
  let Qq : TangentSpace I q := show E from Q
  let Dq : TangentSpace I q := show E from D
  let A : TangentSpace I q := Yx - Yy - Qq
  let Bq : TangentSpace I q := show E from B
  have hB : Bq = Dq - Qq := rfl
  have hab : Yx - Yy - Dq = A + (-Bq) := by
    rw [hB, ← sub_eq_add_neg]
    dsimp only [A]
    exact (sub_sub_sub_cancel_right (Yx - Yy) Dq Qq).symm
  have htri := sqrt_inner_add_le g q A (-Bq)
  simp only [map_neg, neg_apply, neg_neg] at htri
  refine ⟨u, v, hudom, huy, hulen, hvdom, hvq, hvlen, ?_⟩
  change Real.sqrt (g.inner q (Yx - Yy - Dq) (Yx - Yy - Dq)) ≤ _
  rw [hab]
  exact htri.trans ((add_le_add hb he'').trans_eq (by ring))

end DifferentialGeometry.Geometry.Riemannian.Exponential
end
