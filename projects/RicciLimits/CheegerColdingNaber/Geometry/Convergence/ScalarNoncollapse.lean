/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.Convergence.Balls
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.Scalar

/-!
# Scalar noncollapse survives a scalar-flat smooth limit

All-scale scalar noncollapse of the approximating metrics yields the same
polynomial volume lower bound on a complete scalar-flat smooth limit. The proof
uses uniform scalar convergence on a compact ball and actual ball containment.
No assumption that the second limit is itself an original singularity model is
needed. CFSZ uses exponent four. Positive growth implies noncompactness.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.CheegerGromovCompactness

open Integral.Measure Geometry.Curvature

universe u uE uH
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

variable {X : PointedRiemannianSeq.{u, uE, uH} I}
  {P : PointedRiemannianManifold.{u, uE, uH} I} {phi : ℕ → ℕ}

/-- Scalar noncollapse on the approximating manifolds passes to a scalar-flat
limit. The hypothesis is stated for the prescribed subsequence and basepoints. -/
theorem PointedRiemannianConvergenceMaps.volume_ball_lower_bound_of_scalar_noncollapse
    (F : PointedRiemannianConvergenceMaps X P phi) (C : MetricConvergenceData F)
    (hcanonical : ∀ i, C.domain i = CanonicalMetricCompactness.canonicalSourceData F i)
    (hcomplete : MetricComplete P) (hflat : ∀ x, metricScalarAt P.metric x = 0)
    (κ : ℝ) (n : ℕ)
    (hnoncollapse : ∀ i r, 0 < r →
      (∀ y ∈ riemannianBallOf (X.obj (phi i)).metric (X.obj (phi i)).basepoint r,
        metricScalarAt (X.obj (phi i)).metric y ≤ (r ^ 2)⁻¹) →
      ENNReal.ofReal (κ * r ^ n) ≤
        riemannianVolumeMeasure (I := I) (M := (X.obj (phi i)).M)
          (X.obj (phi i)).metric
          (riemannianBallOf (X.obj (phi i)).metric (X.obj (phi i)).basepoint r))
    {R : ℝ} (hR : 0 < R) :
    ENNReal.ofReal (κ * R ^ n) ≤
      riemannianVolumeMeasure (I := I) (M := P.M) P.metric
        (riemannianBallOf P.metric P.basepoint R) := by
  apply F.volume_ball_lower_bound C hcanonical hcomplete κ n ?_ hR
  intro r hr
  have hc : RiemannianMetricComplete (I := I) P.metric :=
    ⟨MetricComplete.complete P hcomplete⟩
  let K := riemannianClosedBallOf P.metric P.basepoint (2 * r)
  have hK : IsCompact K := hc.closedEBall_isCompact P.basepoint (2 * r)
  have hconv := C.converges K hK 2
  rw [show C.domain = CanonicalMetricCompactness.canonicalSourceData F from
    funext hcanonical] at hconv
  have hsconv := pointedScalar_tendstoUniformlyOn_of_canonical_metric_convergence hK hconv
  have hscalar := Metric.tendstoUniformlyOn_iff.mp hsconv (r ^ 2)⁻¹ (by positivity)
  filter_upwards [F.eventually_ball_subset_image_ball C hcanonical hcomplete hr
      (by linarith : r < 2 * r), hscalar] with i hball hi
  apply hnoncollapse i r hr
  intro y hy
  obtain ⟨x, hx, rfl⟩ := hball.2 hy
  have hxclosed : x ∈ riemannianClosedBallOf P.metric P.basepoint (2 * r) := by
    exact (show riemannianEDistOf P.metric P.basepoint x ≤ ENNReal.ofReal (2 * r) from hx.le)
  have hs := hi x hxclosed
  simp only [hflat, Real.dist_eq, zero_sub, abs_neg] at hs
  exact (le_abs_self _).trans hs.le

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
/-- A positive power-law lower volume bound at one center forces noncompactness. -/
theorem PointedRiemannianManifold.not_compactSpace_of_volume_ball_lower_bound
    (P : PointedRiemannianManifold.{u, uE, uH} I) {κ : ℝ} (hκ : 0 < κ)
    {n : ℕ} (hn : 0 < n)
    (hvol : ∀ R : ℝ, 0 < R → ENNReal.ofReal (κ * R ^ n) ≤
      riemannianVolumeMeasure (I := I) (M := P.M) P.metric
        (riemannianBallOf P.metric P.basepoint R)) : ¬ CompactSpace P.M := by
  intro hcompact
  let : CompactSpace P.M := hcompact
  let μ := riemannianVolumeMeasure (I := I) (M := P.M) P.metric
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts P.metric
  have hfinite : μ univ < ⊤ := isCompact_univ.measure_lt_top
  have hlim : Tendsto (fun R : ℝ => ENNReal.ofReal (κ * R ^ n)) atTop (𝓝 ⊤) :=
    ENNReal.tendsto_ofReal_atTop.comp ((tendsto_pow_atTop hn.ne').const_mul_atTop hκ)
  have htop : ⊤ ≤ μ univ := by
    apply le_of_tendsto hlim
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    exact (hvol R hR).trans (measure_mono (subset_univ _))
  exact (not_le_of_gt hfinite) htop

end DifferentialGeometry.CheegerGromovCompactness
