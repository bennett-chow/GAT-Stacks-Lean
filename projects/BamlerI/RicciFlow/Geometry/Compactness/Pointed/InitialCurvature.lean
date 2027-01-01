/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.Scalar
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.BallImage
import DifferentialGeometry.Geometry.Curvature.RiemannPerturbation
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.Pullback
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.Restriction

/-!
# Full initial curvature under pointed convergence to a flat metric

Canonical source metrics are essential: the metric derivatives are measured
against the actual limit metric. The ambient-ball corollary uses genuine
ball coverage by the convergence maps. No future convergence is assumed.
-/

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.CheegerGromovCompactness

open Bundle Filter Manifold Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open DifferentialGeometry.Tensor0SBundle
open scoped _root_.Topology ContDiff Manifold

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

private local instance pointedCurvatureModelComplete : CompleteSpace E :=
  FiniteDimensional.complete ℝ E

private local instance pointedCurvatureManifoldOne {P : Type*} [TopologicalSpace P]
    [ChartedSpace H P] [IsManifold I ∞ P] : IsManifold I 1 P :=
  IsManifold.of_le (I := I) (M := P) (n := ∞) (by decide)

variable {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
  {L : PointedRiemannianManifold.{u, uE, uH} (I := I)} {subseq : ℕ → ℕ}
  (Phi : PointedRiemannianConvergenceMaps (I := I) X L subseq)

private local instance pointedCurvatureLimitTopology : TopologicalSpace L.M := L.topology
private local instance pointedCurvatureLimitCharted : ChartedSpace H L.M := L.charted
private local instance pointedCurvatureLimitSmooth : IsManifold I ∞ L.M := L.smooth
private local instance pointedCurvatureLimitT2 : T2Space L.M := L.t2
private local instance pointedCurvatureLimitSigma : SigmaCompactSpace L.M := L.sigmaCompact

private local instance pointedCurvatureApproxTopology (k : ℕ) :
    TopologicalSpace (X.obj k).M := (X.obj k).topology
private local instance pointedCurvatureApproxCharted (k : ℕ) :
    ChartedSpace H (X.obj k).M := (X.obj k).charted
private local instance pointedCurvatureApproxSmooth (k : ℕ) :
    IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
private local instance pointedCurvatureApproxT2 (k : ℕ) : T2Space (X.obj k).M := (X.obj k).t2
private local instance pointedCurvatureApproxSigma (k : ℕ) :
    SigmaCompactSpace (X.obj k).M := (X.obj k).sigmaCompact

private local instance pointedCurvatureSourceTopology (k : ℕ) :
    TopologicalSpace (MetricSourceDomain (I := I) Phi k) := metricSourceDomainTopology Phi k
private local instance pointedCurvatureSourceCharted (k : ℕ) :
    ChartedSpace H (MetricSourceDomain (I := I) Phi k) := metricSourceDomainChartedSpace Phi k
private local instance pointedCurvatureSourceSmooth (k : ℕ) :
    IsManifold I ∞ (MetricSourceDomain (I := I) Phi k) := metric_source_domain_smooth Phi k
private local instance pointedCurvatureSourceT2 (k : ℕ) :
    T2Space (MetricSourceDomain (I := I) Phi k) := metric_source_domain_t2 Phi k
private local instance pointedCurvatureSourceSigma (k : ℕ) :
    SigmaCompactSpace (MetricSourceDomain (I := I) Phi k) :=
  metric_source_domain_sigma_compact Phi k
    (PointedRiemannianConvergenceMaps.isSigmaCompact_source Phi k)

private local instance pointedCurvatureTargetTopology (k : ℕ) :
    TopologicalSpace (MetricTargetDomain (I := I) Phi k) := metricTargetDomainTopology Phi k
private local instance pointedCurvatureTargetCharted (k : ℕ) :
    ChartedSpace H (MetricTargetDomain (I := I) Phi k) := metricTargetDomainChartedSpace Phi k
private local instance pointedCurvatureTargetSmooth (k : ℕ) :
    IsManifold I ∞ (MetricTargetDomain (I := I) Phi k) := metric_target_domain_smooth Phi k
private local instance pointedCurvatureTargetT2 (k : ℕ) :
    T2Space (MetricTargetDomain (I := I) Phi k) := metric_target_domain_t2 Phi k
private local instance pointedCurvatureTargetSigma (k : ℕ) :
    SigmaCompactSpace (MetricTargetDomain (I := I) Phi k) :=
  metric_target_domain_sigma_compact Phi k
    (PointedRiemannianConvergenceMaps.isSigmaCompact_target Phi k)

variable {Phi}

/-- Canonical pointed C² convergence to a flat limit gives uniformly small
full curvature on each compact part of the limit, through the actual maps. -/
theorem pointedCurvature_eventually_small_of_flat_canonical_convergence
    {K : Set L.M} (hK : IsCompact K)
    (hconv : metricSourceConvergesOn (I := I) Phi
      (CanonicalMetricCompactness.canonicalSourceData Phi) K 2)
    (hflat : ∀ x ∈ K, curvDerivNorm 0 L.metric x = 0)
    {eta : ℝ} (heta : 0 < eta) :
    ∀ᶠ k in atTop, ∀ x ∈ K,
      curvDerivNorm 0 (X.obj (subseq k)).metric (Phi.map k x) < eta := by
  let n : ℝ := Module.finrank ℝ E
  let B : ℝ := 1440 * n ^ 2
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let delta := min (1 / 2 : ℝ) (eta / (B + 1))
  have hd : 0 < delta := by dsimp [delta]; positivity
  have hdhalf : delta ≤ 1 / 2 := min_le_left _ _
  have hdB : B * delta < eta := by
    have hh := (le_div_iff₀ (by positivity : 0 < B + 1)).mp
      (min_le_right (1 / 2 : ℝ) (eta / (B + 1)))
    change delta * (B + 1) ≤ eta at hh
    nlinarith
  obtain ⟨N, hN⟩ := hconv delta hd
  filter_upwards [eventually_ge_atTop N] with k hk
  intro x hx
  obtain ⟨hsource, hsup⟩ := hN k hk
  let xu : MetricSourceDomain (I := I) Phi k := ⟨x, hsource hx⟩
  let gU := L.metric.restrictOpen (I := I) (metricSourceOpenSubset Phi k)
  let hU := Diffeomorph.pullbackMetric (I := I)
    ((X.obj (subseq k)).metric.restrictOpen (I := I) (metricTargetOpenSubset Phi k))
    (metricSourceTargetDiffeomorph Phi k)
  have hc : IsCompact (metricSourceCompactSet (I := I) Phi k K) :=
    metric_source_compact_set_is_compact (I := I) Phi k hK hsource
  change metricDerivNormSupOn (I := I)
    (metricSourceCompactSet (I := I) Phi k K) 2 hU gU gU < delta at hsup
  have hjet (a : ℕ) (ha : a ≤ 2) : metricDerivNorm a hU gU gU xu ≤ delta :=
    (derivNorm_le_sup hc ha hU gU gU (x := xu) hx).trans hsup.le
  have hz : Real.sqrt (normSq0S gU xu 4 (metricRm04At gU xu)) = 0 := by
    have hh := curvDerivNorm_restrictOpen L.metric (metricSourceOpenSubset Phi k) 0 xu
    rw [hflat x hx] at hh
    change Real.sqrt (normSq0S gU xu 4 (metricRm04 gU xu)) = 0 at hh
    simpa only [metricRm04_apply] using hh
  have hb := sqrt_normSq_metricRm04At_le_of_metricDerivNorm_le gU hU xu hdhalf hjet
  rw [hz] at hb
  have hb' : curvDerivNorm 0 hU xu < eta := by
    change Real.sqrt (normSq0S hU xu 4 (metricRm04 hU xu)) < eta
    rw [metricRm04_apply]
    apply hb.trans_lt
    convert hdB using 1
    dsimp [B, n]
    ring
  have hpull : curvDerivNorm 0 hU xu =
      curvDerivNorm 0 (X.obj (subseq k)).metric (Phi.map k x) := by
    calc
      _ = curvDerivNorm 0
          ((X.obj (subseq k)).metric.restrictOpen (metricTargetOpenSubset Phi k))
          (metricSourceTargetDiffeomorph Phi k xu) :=
        curvDerivNorm_pullbackMetricCross _ _ _ _
      _ = _ := by
        have hh := curvDerivNorm_restrictOpen (X.obj (subseq k)).metric
          (metricTargetOpenSubset Phi k) 0 (metricSourceTargetDiffeomorph Phi k xu)
        erw [metric_source_target_diffeomorph_apply] at hh
        exact hh
  rwa [hpull] at hb'

/-- The same eventual index controls every point in an actual ambient ball.
Coverage is proved from canonical convergence and completeness of the limit. -/
theorem pointedCurvature_eventually_small_on_ambient_ball
    [NeZero (Module.finrank ℝ E)]
    (C : MetricConvergenceData Phi)
    (hcanonical : ∀ k, C.domain k = CanonicalMetricCompactness.canonicalSourceData Phi k)
    (hcomplete : MetricComplete L) (hflat : ∀ x, curvDerivNorm 0 L.metric x = 0)
    {R eta : ℝ} (heta : 0 < eta) :
    ∀ᶠ k in atTop, ∀ x ∈ riemannianBallOf (X.obj (subseq k)).metric
      (X.obj (subseq k)).basepoint R,
      curvDerivNorm 0 (X.obj (subseq k)).metric x < eta := by
  let K := riemannianClosedBallOf L.metric L.basepoint (2 * R + 1)
  have hc : RiemannianMetricComplete L.metric := ⟨MetricComplete.complete L hcomplete⟩
  have hK : IsCompact K := hc.closedEBall_isCompact _ _
  have hconv : metricSourceConvergesOn Phi
      (CanonicalMetricCompactness.canonicalSourceData Phi) K 2 := by
    have h := C.converges K hK 2
    rwa [show C.domain = CanonicalMetricCompactness.canonicalSourceData Phi from
      funext hcanonical] at h
  have href : ∀ i, (C.domain i).referenceMetric = (C.domain i).limitMetric := by
    intro i
    rw [hcanonical]
    rfl
  have hsmall := pointedCurvature_eventually_small_of_flat_canonical_convergence
    hK hconv (fun x _ => hflat x) heta
  have hcover := Phi.eventually_ball_subset_image_closed_ball C href hcomplete L.basepoint
    (A := R) (R := 2 * R + 1) (L := 2) (by norm_num) (by linarith)
  filter_upwards [hsmall, hcover] with k hk hcov
  intro x hx
  rw [← Phi.basepoint_map k] at hx
  obtain ⟨y, hy, rfl⟩ := hcov.2 hx
  exact hk y hy

end DifferentialGeometry.CheegerGromovCompactness
