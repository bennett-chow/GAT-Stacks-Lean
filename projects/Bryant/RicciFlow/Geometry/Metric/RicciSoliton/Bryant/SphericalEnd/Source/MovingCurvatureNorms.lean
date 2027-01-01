/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.SpatialEndJets
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.MarkedMovingJets
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Angular.PullbackCoefficientLimit
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.LocalPullbackScaling
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.Curvature.TowerBridge

/-! # Intrinsic curvature derivatives at moving points of smooth four-dimensional limits -/
noncomputable section
open Set Filter Manifold DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.CheegerGromovCompactness BryantLaw BryantBlueprint
open scoped Topology ContDiff Manifold
namespace BryantBlueprint.SphericalEnd

private def ballCoordinates (x : Cart) (r : ℝ) (hr : 0 < r) :
    PartialDiffeomorph (𝓡 4) (𝓡 4) Cart Cart ∞ where
  toPartialEquiv := (OpenPartialHomeomorph.univBall x r).toPartialEquiv
  open_source := (OpenPartialHomeomorph.univBall _ _).open_source
  open_target := (OpenPartialHomeomorph.univBall _ _).open_target
  contMDiffOn_toFun := OpenPartialHomeomorph.contDiff_univBall.contMDiff.contMDiffOn
  contMDiffOn_invFun := by
    rw [OpenPartialHomeomorph.univBall_target _ hr]
    exact OpenPartialHomeomorph.contDiffOn_univBall_symm.contMDiffOn

/-- All covariant curvature norms converge even when the evaluation points move.
A compressed chart lets us use full Euclidean metric jets without extending a
positive metric across the edge of a coordinate domain. -/
theorem tendsto_curvature_norm_of_metric_limit {d : ℕ} (hd : d = 4)
    {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc d) M] [IsManifold (𝓡 d) ∞ M]
    [T2Space M] [SigmaCompactSpace M] {G : ℕ → SmoothRiemannianMetric (𝓡 d) M}
    {g R : SmoothRiemannianMetric (𝓡 d) M} (hc : MetricCInfConvergenceOnCompacts G g R)
    {p : ℕ → M} {x : M} (hp : Tendsto p atTop (𝓝 x)) (k : ℕ) :
    Tendsto (fun n => curvDerivNorm k (G n) (p n)) atTop (𝓝 (curvDerivNorm k g x)) := by
  subst d
  let c := DifferentialGeometry.PartialDiffeomorph.extChartAt (𝓡 4) ∞ x
  have hx : x ∈ c.source := mem_extChartAt_source x
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp c.open_target (c x) (c.map_source hx)
  let b := ballCoordinates (c x) r hr
  have hbs (y : Cart) : y ∈ b.source := by
    change y ∈ (OpenPartialHomeomorph.univBall (c x) r).source
    simp
  have hbt (y : Cart) : b y ∈ c.target := by
    apply hball
    have hy := b.map_source (hbs y)
    change _ ∈ (OpenPartialHomeomorph.univBall (c x) r).target at hy
    rwa [OpenPartialHomeomorph.univBall_target _ hr] at hy
  let F := b.trans c.symm
  have hF (y : Cart) : y ∈ F.source := ⟨hbs y, hbt y⟩
  have hloc : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ F :=
    fun y => F.isLocalDiffeomorphAt _ _ _ (hF y)
  have hFx : F 0 = x := by
    change c.symm (b 0) = x
    rw [show b 0 = c x from OpenPartialHomeomorph.univBall_apply_zero _ _]
    exact c.left_inv hx
  have hxt : x ∈ F.target := hFx ▸ F.map_source (hF 0)
  have ht := hp.eventually (F.open_target.mem_nhds hxt)
  have hq := ((F.contMDiffOn_invFun.continuousOn.continuousAt
    (F.open_target.mem_nhds hxt)).tendsto).comp hp
  have hi (m : SmoothRiemannianMetric (𝓡 4) M) :
      pullbackMetricCoefficients m F = euclideanGram (localPullMetric m F hloc) := by
    funext y
    ext v w
    exact (localPullMetric_inner m F hloc y v w).symm
  have sm (m : SmoothRiemannianMetric (𝓡 4) M) : ContDiff ℝ ∞ (pullbackMetricCoefficients m F) :=
    contDiffOn_univ.mp (contDiffOn_pullback_metric_coefficients m isOpen_univ
      hloc.contMDiff.contMDiffOn)
  have h := jetsConverge_of_compact_open isOpen_univ (fun n => sm (G n)) (sm g)
    (hc.pullback_coefficients isOpen_univ hloc.contMDiff.contMDiffOn) hq (mem_univ _)
  simp only [hi] at h
  have hnorm := (tendsto_spatial_curvature_jet_normSq h k).sqrt
  have heq (m : SmoothRiemannianMetric (𝓡 4) M) (y : Cart) :
      Real.sqrt (Tensor0SBundle.normSq0S (localPullMetric m F hloc) y (4+k)
        (iterCov (localPullMetric m F hloc) 4
          (Geometry.Curvature.metricRm04 (localPullMetric m F hloc)) k y)) =
        curvDerivNorm k m (F y) := by
    rw [← curvDerivNorm_localPullMetric m F hloc k y]
    simp only [curvDerivNorm, curvDerivNormSq, curvCovDeriv_normSq_eq]
  simp only [heq] at hnorm
  have hlim : curvDerivNorm k g (F (F.invFun x)) = curvDerivNorm k g x :=
    congrArg (curvDerivNorm k g) (F.right_inv hxt)
  rw [hlim] at hnorm
  exact hnorm.congr' (ht.mono fun n hn => congrArg (curvDerivNorm k (G n)) (F.right_inv hn))

end BryantBlueprint.SphericalEnd
