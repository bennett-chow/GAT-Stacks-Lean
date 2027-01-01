/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Compactness.LocalCurvatureBound
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.BallImage
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Compactness.Construction

/-! # The same pointed maps transfer a local source curvature bound -/
set_option autoImplicit false
noncomputable section
open Set Filter Manifold TopologicalSpace DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.Pseudolocality.Compactness
universe u uE uH
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

/-- A bound on each source terminal ball passes to the local flow limit on
its half-radius ball. The local maps agree with the same pointed convergence
maps, so terminal metric convergence captures all their images. -/
theorem local_limit_curvature_bound
    {X : PointedRiemannianSeq.{u, uE, uH} I} {P : PointedRiemannianManifold.{u, uE, uH} I}
    {f : ℕ → ℕ} (hf : StrictMono f) (F : PointedRiemannianConvergenceMaps X P f)
    (C : MetricConvergenceData F)
    (hcanonical : ∀ i, C.domain i = CanonicalMetricCompactness.canonicalSourceData F i)
    (hcomplete : MetricComplete P) {r : ℝ} (hr : 0 < r)
    (V : Opens P.M) (hV : (V : Set P.M) = riemannianBallOf P.metric P.basepoint (r / 2))
    (W : ∀ i, Opens (X.obj i).M)
    (h : ∀ i, ℝ → SmoothRiemannianMetric I (W i))
    (g : ℝ → SmoothRiemannianMetric I V) (N : ℕ)
    (φ : ∀ i, N ≤ i → V → W (f i))
    (hφ : ∀ i (hi : N ≤ i), IsLocalDiffeomorph I I ∞ (φ i hi))
    (hmap : ∀ i (hi : N ≤ i) (z : V), (φ i hi z : (X.obj (f i)).M) = F.map i z)
    {a b K : ℝ}
    (hconv : ∀ A : Set V, IsCompact A → ∀ ε : ℝ, 0 < ε →
      ∃ i0 : ℕ, ∀ i ≥ i0, ∃ hi : N ≤ i, ∀ t ∈ Icc a b,
        metricDerivNormSupOn A 2 (localPullMetric (h (f i) t) (φ i hi) (hφ i hi))
          (g t) (P.metric.restrictOpen V) < ε)
    (hbound : ∀ᶠ i in atTop, ∀ t ∈ Icc a b, ∀ x : W i,
      (x : (X.obj i).M) ∈ riemannianClosedBallOf (X.obj i).metric (X.obj i).basepoint r →
        curvDerivNorm 0 (h i t) x ≤ K) :
    ∀ t ∈ Icc a b, ∀ x : V, curvDerivNorm 0 (g t) x ≤ K := by
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  have href (i : ℕ) : (C.domain i).referenceMetric = (C.domain i).limitMetric := by
    rw [hcanonical]
    rfl
  have hcapture := F.eventually_image_closed_ball_subset C href hcomplete P.basepoint
    (show 0 ≤ r / 2 by positivity) (by norm_num : (1 : ℝ) < 3 / 2)
  intro t ht
  apply RicciFlow.Geometry.Compactness.curvature_bound_of_eventual_local_pullback_convergence
    (fun i => W (f i)) (fun i => h (f i) t) (g t) (P.metric.restrictOpen V) N φ hφ
    (fun A hA ε hε => by
      obtain ⟨i0, hi0⟩ := hconv A hA ε hε
      exact ⟨i0, fun i hi => let ⟨hNi, hb⟩ := hi0 i hi; ⟨hNi, hb t ht⟩⟩)
  filter_upwards [hcapture, hf.tendsto_atTop.eventually hbound] with i hi hb hNi x
  apply hb t ht (φ i hNi x)
  rw [hmap]
  have hx : (x : P.M) ∈ riemannianClosedBallOf P.metric P.basepoint (r / 2) := by
    have hx := x.property
    change (x : P.M) ∈ (V : Set P.M) at hx
    rw [hV] at hx
    change riemannianEDistOf P.metric P.basepoint x < ENNReal.ofReal (r / 2) at hx
    exact hx.le
  have himg := hi.2 ⟨x, hx, rfl⟩
  have hbase : F.map i P.basepoint = (X.obj (f i)).basepoint := F.basepoint_map i
  rw [hbase] at himg
  change riemannianEDistOf (X.obj (f i)).metric (X.obj (f i)).basepoint (F.map i x) ≤
    ENNReal.ofReal (3 / 2 * (r / 2)) at himg
  exact himg.trans (ENNReal.ofReal_le_ofReal (by linarith))

end RicciFlow.Pseudolocality.Compactness
