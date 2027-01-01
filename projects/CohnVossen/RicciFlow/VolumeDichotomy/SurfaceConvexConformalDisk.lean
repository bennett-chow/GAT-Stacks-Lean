/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.SurfaceConvexDisk
import RicciFlow.VolumeDichotomy.SurfaceDiskPullback
import RicciFlow.VolumeDichotomy.PositiveSurfacePlane
import DifferentialGeometry.Geometry.Metric.Distance.Finiteness

/-! # Curvature mass of an intrinsically convex conformal disk

The actual metric is complete and the closed Euclidean unit disk is totally
convex. Conformality is needed only on the open disk. Boundary Hessian
positivity and the signed boundary curvature are conclusions of these inputs.
-/
noncomputable section
open Bundle Manifold Set MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Topology
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
private theorem normSq_tangent_hessian_nonneg_of_complete_convex_disk
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℂ) ℂ)
    (hcomplete : RiemannianMetricComplete g)
    (hconvex : SurfaceTotallyConvex g (Metric.closedBall (0 : ℂ) 1))
    {z : ℂ} (hz : ‖z‖ = 1) :
    0 ≤ abstractHessian g (fun w : ℂ => ‖w‖ ^ 2) z
      (Complex.I * z) (Complex.I * z) := by
  let D : Set ℂ := Metric.closedBall (0 : ℂ) 1
  have hsublevel : {w : ℂ | ‖w‖ ^ 2 ≤ 1} = D := by
    ext w
    simp only [D, Metric.mem_closedBall, dist_zero_right, mem_ofPred_eq]
    constructor
    · intro h
      nlinarith [norm_nonneg w]
    · intro h
      nlinarith [norm_nonneg w]
  have hfrontier : z ∈ frontier D := by
    change z ∈ frontier (Metric.closedBall (0 : ℂ) 1)
    rw [frontier_closedBall (0 : ℂ) (by norm_num : (1 : ℝ) ≠ 0)]
    simpa only [Metric.mem_sphere, dist_zero_right] using hz
  have hψ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ (fun w : ℂ => ‖w‖ ^ 2) :=
    (contDiff_norm_sq ℝ).contMDiff
  have htangent : mvfderiv (I := 𝓘(ℝ, ℂ)) (fun w : ℂ => ‖w‖ ^ 2) z
      (Complex.I * z) = 0 := by
    rw [mvfderiv_eq_fderiv]
    change fderiv ℝ (fun w : ℂ => ‖w‖ ^ 2) z (Complex.I * z) = 0
    rw [fderiv_norm_sq_apply]
    simp only [two_smul, add_apply, innerSL_apply_apply]
    have horth : inner ℝ z (Complex.I * z) = 0 := by
      simp [Complex.inner, Complex.mul_re, Complex.mul_im, mul_comm]
    rw [horth, zero_add]
  let : SigmaCompactSpace ℂ := inferInstance
  let : ConnectedSpace ℂ := inferInstance
  let I := 𝓘(ℝ, ℂ)
  let : NeZero (Module.finrank ℝ ℂ) := ⟨by rw [Complex.finrank_real_complex]; norm_num⟩
  let : IsManifold I 1 ℂ := IsManifold.of_le (n := ∞) (by decide)
  let : T2Space (TangentBundle I ℂ) := inferInstance
  let : RiemannianBundle (fun x : ℂ => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle ℂ (fun x : ℂ => TangentSpace I x) :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  let : EMetricSpace ℂ := EMetricSpace.ofRiemannianMetric I ℂ
  let : PseudoEMetricSpace ℂ :=
    (EMetricSpace.ofRiemannianMetric I ℂ).toPseudoEMetricSpace
  let : MetricSpace ℂ := EMetricSpace.toMetricSpace (fun x y => by
    change riemannianEDistOf g x y ≠ (⊤ : ENNReal)
    exact riemannianEDistOf_ne_top g x y)
  let : PseudoMetricSpace ℂ := (inferInstance : MetricSpace ℂ).toPseudoMetricSpace
  let : PseudoEMetricSpace ℂ :=
    (inferInstance : MetricSpace ℂ).toEMetricSpace.toPseudoEMetricSpace
  let : UniformSpace ℂ := (inferInstance : PseudoEMetricSpace ℂ).toUniformSpace
  let : IsRiemannianManifold I ℂ := ⟨fun _ _ => rfl⟩
  let : CompleteSpace ℂ := hcomplete.complete
  have hmetric : IsMetricNorm g := isMetricNorm_of_riemannianBundle g
  have hconvex' : IsTotallyConvex g {w : ℂ | ‖w‖ ^ 2 ≤ 1} := by
    rw [hsublevel]
    exact hconvex
  apply covariantHessian_nonneg_tangent_of_totallyConvex_sublevel g hmetric hψ hconvex'
    (by simpa only [hsublevel] using hfrontier) (by rw [hz]; norm_num) (Complex.I * z) htangent

/-- Total convexity of the disk gives the pointwise signed boundary curvature
inequality, even when conformal agreement is known only on the open disk. -/
theorem conformalCircleGeodesicCurvature_nonneg_of_complete_convex_disk
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℂ) ℂ)
    (hcomplete : RiemannianMetricComplete g)
    (hconvex : SurfaceTotallyConvex g (Metric.closedBall (0 : ℂ) 1))
    {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f)
    (heq : ∀ x ∈ Metric.ball (0 : ℂ) 1,
      ∀ v w : TangentSpace 𝓘(ℝ, ℂ) x,
      g.inner x v w = (conformalEuclideanMetric f hf).inner x v w)
    {z : ℂ} (hz : ‖z‖ = 1) :
    0 ≤ conformalCircleGeodesicCurvature f hf z := by
  let U : TopologicalSpace.Opens ℂ := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
  have hx : z ∈ closure (U : Set ℂ) := by
    rw [show closure (U : Set ℂ) = Metric.closedBall (0 : ℂ) 1 from
      closure_ball (0 : ℂ) (by norm_num : (1 : ℝ) ≠ 0)]
    simpa only [Metric.mem_closedBall, dist_zero_right, hz] using (le_refl (1 : ℝ))
  have hH := normSq_tangent_hessian_nonneg_of_complete_convex_disk g hcomplete hconvex hz
  have hlocal := abstractHessian_eq_of_metric_eqOn_closure g (conformalEuclideanMetric f hf)
    U heq (contDiff_norm_sq ℝ).contMDiff z hx (Complex.I * z) (Complex.I * z)
  have hH' := hlocal ▸ hH
  exact conformalCircleGeodesicCurvature_nonneg_of_normSq_tangent_hessian hf hz hH'

/-- A complete metric with a totally convex closed unit disk has scalar mass
at most `4π` there when scalar is nonnegative and the metric is conformal on
the open unit disk. No boundary curvature or Hessian assumptions are required. -/
theorem complete_convex_localConformalDisk_scalar_mass_le_four_pi
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℂ) ℂ)
    (hcomplete : RiemannianMetricComplete g)
    (hconvex : SurfaceTotallyConvex g (Metric.closedBall (0 : ℂ) 1))
    {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f)
    (heq : ∀ x ∈ Metric.ball (0 : ℂ) 1,
      ∀ v w : TangentSpace 𝓘(ℝ, ℂ) x,
      g.inner x v w = (conformalEuclideanMetric f hf).inner x v w)
    (hscalar : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, 0 ≤ metricScalarAt g z) :
    positiveScalarCurvatureMeasure g (Metric.closedBall (0 : ℂ) 1) ≤
      ENNReal.ofReal (4 * Real.pi) := by
  let U : TopologicalSpace.Opens ℂ := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
  have hclosure : closure (U : Set ℂ) = Metric.closedBall (0 : ℂ) 1 := by
    exact closure_ball (0 : ℂ) (by norm_num : (1 : ℝ) ≠ 0)
  apply localConformalDisk_scalar_mass_le_four_pi g hf U
    (by rw [hclosure]) heq hscalar
  apply intervalIntegral.integral_nonneg_of_forall (by linarith [Real.pi_pos])
  intro θ
  let z : ℂ := Complex.polarCoord.symm (1, θ)
  have hz : ‖z‖ = 1 := by simp [z]
  exact mul_nonneg
    (conformalCircleGeodesicCurvature_nonneg_of_complete_convex_disk g hcomplete hconvex hf heq hz)
    (Real.sqrt_nonneg _)

end RicciFlow.VolumeDichotomy
