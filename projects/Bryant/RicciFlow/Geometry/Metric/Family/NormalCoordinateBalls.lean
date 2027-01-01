/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.Family.NormalFrameInverse
import RicciFlow.Geometry.Exponential.MetricBall

/-!
# Closed normal-coordinate balls and actual distance

The Euclidean frame coordinates retain the explicit metric norm. Injectivity
of the actual normal map gives the radial distance law, and its actual inverse
identifies every smaller closed coordinate ball with the metric closed ball.
These laws provide compact support domains for normal-coordinate integration.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Bundle Manifold
open scoped ContDiff Topology Manifold ENNReal InnerProductSpace
open DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison (gBall)
namespace DifferentialGeometry.Geometry.Riemannian.Exponential
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

/-- The norm of actual orthonormal frame coordinates is the explicit metric
norm of the tangent vector, with no metric-family norm instance. -/
theorem norm_orthonormalFrameCoordinates
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (e : Fin (Module.finrank ℝ E) → ∀ p : ℝ × M, TangentSpace I p.2)
    (g : ℝ → SmoothRiemannianMetric I M) (p : ℝ × M)
    (he : ∀ i j, (g p.1).inner p.2 (e i p) (e j p) = if i = j then 1 else 0)
    (w : TangentSpace I p.2) :
    ‖orthonormalFrameCoordinates b e g p w‖ = Real.sqrt ((g p.1).inner p.2 w w) := by
  have h := orthonormalFrameVector_inner b e g p he
    (orthonormalFrameCoordinates b e g p w) (orthonormalFrameCoordinates b e g p w)
  rw [orthonormalFrameVector_coordinates b e g p he w, real_inner_self_eq_norm_sq] at h
  rw [h, Real.sqrt_sq (norm_nonneg _)]

variable [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [T2Space M] [SigmaCompactSpace M] [T2Space (TangentBundle I M)]

/-- Injectivity of the actual exponential/frame map on a Euclidean ball gives
the exact radial Riemannian distance on that ball. -/
theorem normalCoordinate_riemannianEDistOf_eq
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (e : Fin (Module.finrank ℝ E) → ∀ p : ℝ × M, TangentSpace I p.2)
    (g : ℝ → SmoothRiemannianMetric I M) (p : ℝ × M)
    (he : ∀ i j, (g p.1).inner p.2 (e i p) (e j p) = if i = j then 1 else 0)
    (hcomplete : RiemannianMetricComplete (g p.1)) {r : ℝ}
    (hinj : InjOn (fun v => expMap (g p.1) p.2 (orthonormalFrameVector b e p v))
      (Metric.ball 0 r)) {v : E} (hv : v ∈ Metric.ball 0 r) :
    riemannianEDistOf (g p.1) p.2
      (expMap (g p.1) p.2 (orthonormalFrameVector b e p v)) = ENNReal.ofReal ‖v‖ := by
  have hExp : InjOn (expMap (g p.1) p.2) (gBall (g p.1) p.2 r) := by
    intro w hw z hz hwz
    have hwc : orthonormalFrameCoordinates b e g p w ∈ Metric.ball (0 : E) r := by
      rw [Metric.mem_ball, dist_zero_right, norm_orthonormalFrameCoordinates b e g p he]
      exact hw
    have hzc : orthonormalFrameCoordinates b e g p z ∈ Metric.ball (0 : E) r := by
      rw [Metric.mem_ball, dist_zero_right, norm_orthonormalFrameCoordinates b e g p he]
      exact hz
    have hc := hinj hwc hzc (by
      simpa only [orthonormalFrameVector_coordinates b e g p he] using hwz)
    have h := congrArg (orthonormalFrameVector b e p) hc
    simpa only [orthonormalFrameVector_coordinates b e g p he] using h
  have hn : Real.sqrt ((g p.1).inner p.2 (orthonormalFrameVector b e p v)
      (orthonormalFrameVector b e p v)) = ‖v‖ := by
    rw [orthonormalFrameVector_inner b e g p he, real_inner_self_eq_norm_sq,
      Real.sqrt_sq (norm_nonneg _)]
  have h := riemannianEDistOf_expMap_eq_of_injOn_gBall (g p.1) hcomplete p.2 hExp
    (v := orthonormalFrameVector b e p v) (by
      rw [hn]
      simpa only [Metric.mem_ball, dist_zero_right] using hv)
  simpa only [hn] using h

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M]
  [SigmaCompactSpace M] [T2Space (TangentBundle I M)] in
/-- The actual normal inverse and radial law identify each smaller nonnegative
closed coordinate ball with the actual metric closed ball, including radius zero. -/
theorem normalCoordinate_image_closedBall
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (e : Fin (Module.finrank ℝ E) → ∀ p : ℝ × M, TangentSpace I p.2)
    (g : ℝ → SmoothRiemannianMetric I M) (p : ℝ × M) {r R : ℝ}
    (hR : 0 ≤ R) (hRr : R < r)
    (Ψ : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞)
    (hsrc : Ψ.source = Metric.ball 0 r)
    (htgt : Ψ.target = riemannianBallOf (g p.1) p.2 r)
    (hY : Ψ.toFun = (fun v => expMap (g p.1) p.2 (orthonormalFrameVector b e p v)))
    (hd : ∀ v ∈ Metric.ball (0 : E) r, riemannianEDistOf (g p.1) p.2
      (expMap (g p.1) p.2 (orthonormalFrameVector b e p v)) = ENNReal.ofReal ‖v‖) :
    (fun v => expMap (g p.1) p.2 (orthonormalFrameVector b e p v)) '' Metric.closedBall 0 R =
      riemannianClosedBallOf (g p.1) p.2 R := by
  ext y
  constructor
  · rintro ⟨v, hv, rfl⟩
    have hvr : v ∈ Metric.ball (0 : E) r := (Metric.closedBall_subset_ball hRr) hv
    change riemannianEDistOf (g p.1) p.2
      (expMap (g p.1) p.2 (orthonormalFrameVector b e p v)) ≤ ENNReal.ofReal R
    rw [hd v hvr]
    apply ENNReal.ofReal_le_ofReal
    simpa only [Metric.mem_closedBall, dist_zero_right] using hv
  · intro hy
    have hyt : y ∈ Ψ.target := by
      rw [htgt]
      exact hy.trans_lt ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hR).mpr hRr)
    have hv : Ψ.invFun y ∈ Metric.ball (0 : E) r := by
      rw [← hsrc]
      exact Ψ.map_target hyt
    have heq : expMap (g p.1) p.2
        (orthonormalFrameVector b e p (Ψ.invFun y)) = y := by
      have h := Ψ.right_inv hyt
      change Ψ.toFun (Ψ.invFun y) = y at h
      rwa [hY] at h
    refine ⟨Ψ.invFun y, ?_, heq⟩
    change riemannianEDistOf (g p.1) p.2 y ≤ ENNReal.ofReal R at hy
    rw [← heq, hd _ hv] at hy
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (ENNReal.ofReal_le_ofReal_iff hR).mp hy

end DifferentialGeometry.Geometry.Riemannian.Exponential
