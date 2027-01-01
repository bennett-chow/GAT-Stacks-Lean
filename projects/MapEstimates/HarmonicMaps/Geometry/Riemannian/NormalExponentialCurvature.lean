/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.Riemannian.NormalExponentialCompactBall
import HarmonicMaps.Geometry.Riemannian.SectionalJacobiBounds
import DifferentialGeometry.Geometry.Comparison.InjectivityRadius.Basic
import DifferentialGeometry.Geometry.Exponential.ConjugatePoint.CurvatureBound

import HarmonicMaps.Geometry.Riemannian.ExponentialDistance

/-! # Actual normal windows from sectional geometry and exponential injectivity -/
noncomputable section
open Bundle Manifold Set DifferentialGeometry
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open Exponential Variation VolumeComparison
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Sectional smallness on the actual metric ball and framed exponential
injectivity produce a genuine local diffeomorphism throughout the tangent ball. -/
theorem isLocalDiffeomorphOn_framedExpMap_of_sectional_bound
    (g : SmoothRiemannianMetric I M) (p : M) {K R : ℝ}
    (hinj : InjOn (framedExpMap g p) (Metric.ball (0 : E) R))
    (hsmall : K ^ 2 * R ^ 2 < (Real.pi / 2) ^ 2)
    (hsec : ∀ z ∈ riemannianBallOf g p R, ∀ v w : TangentSpace I z,
      LinearIndependent ℝ ![v, w] → |sectionalCurvature g z v w| ≤ K ^ 2) :
    IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞ (framedExpMap g p) (Metric.ball (0 : E) R) := by
  have hdom : ∀ z ∈ Metric.ball (0 : E) R, normalFrame g p z ∈ expDomain g p :=
    fun _ hz => exp_dom_of_inj g p hinj hz
  apply isLocalDiffeomorphOn_framedExpMap g p Metric.isOpen_ball hdom
  intro z hz
  have hzn : ‖z‖ < R := by simpa only [Metric.mem_ball, dist_zero_right] using hz
  have hR : 0 < R := (norm_nonneg z).trans_lt hzn
  let v : TangentSpace I p := normalFrame g p z
  have hv : v ∈ expDomain g p := hdom z hz
  have hk : K ^ 2 * ‖z‖ ^ 2 < (Real.pi / 2) ^ 2 :=
    (mul_le_mul_of_nonneg_left
      ((sq_le_sq₀ (norm_nonneg z) hR.le).mpr hzn.le) (sq_nonneg K)).trans_lt hsmall
  have hD := injective_mfderiv_expMap_of_curvature_upper_bound g p
    (show E from v) hv hk (fun t ht w => by
      have htdom := smul_mem_expDomain hv ⟨ht.1.le, ht.2.le⟩
      have hd := riemannianEDistOf_expMap_le g p htdom
      rw [sqrt_inner_smul, abs_of_nonneg ht.1.le] at hd
      have hvlen : Real.sqrt (g.inner p v v) = ‖z‖ := normalFrame_sqrt g p z
      rw [hvlen] at hd
      have hb : radialCurve g p (show E from v) t ∈ riemannianBallOf g p R := by
        apply hd.trans_lt
        apply (ENNReal.ofReal_lt_ofReal_iff hR).mpr
        exact (mul_le_of_le_one_left (norm_nonneg z) ht.2.le).trans_lt hzn
      have hc := abs_riemannOp_inner_le_metric_product g _ (sq_nonneg K) (hsec _ hb) w
        (curveVelocity (I := I) (radialCurve g p (show E from v)) t)
      have hs : g.inner (radialCurve g p (show E from v) t)
          (curveVelocity (I := I) (radialCurve g p (show E from v)) t)
          (curveVelocity (I := I) (radialCurve g p (show E from v)) t) =
          g.inner p v v :=
        inner_curveVelocity_expMap_smul g p (show E from v) htdom
      have hvnorm : g.inner p v v = ‖z‖ ^ 2 := normalFrame_normSq g p z
      have hc' := (le_abs_self _).trans hc
      rw [hs, hvnorm] at hc'
      convert hc' using 1
      ring)
  rw [mfderiv_framedExpMap g p hv]
  exact hD.comp (normalFrame g p).injective

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Every strictly smaller original closed ball is compact under the same
actual exponential injectivity and sectional-curvature window. -/
theorem isCompact_riemannianClosedBallOf_of_sectional_bound
    (g : SmoothRiemannianMetric I M) (p : M) {K R r : ℝ}
    (hinj : InjOn (framedExpMap g p) (Metric.ball (0 : E) R))
    (hsmall : K ^ 2 * R ^ 2 < (Real.pi / 2) ^ 2)
    (hsec : ∀ z ∈ riemannianBallOf g p R, ∀ v w : TangentSpace I z,
      LinearIndependent ℝ ![v, w] → |sectionalCurvature g z v w| ≤ K ^ 2)
    (hr : 0 ≤ r) (hrR : r < R) :
    IsCompact (riemannianClosedBallOf g p r) :=
  isCompact_riemannianClosedBallOf_of_framedExpMap g p hr hrR
    (fun _ hz => exp_dom_of_inj g p hinj hz)
    (isLocalDiffeomorphOn_framedExpMap_of_sectional_bound g p hinj hsmall hsec)

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
end
