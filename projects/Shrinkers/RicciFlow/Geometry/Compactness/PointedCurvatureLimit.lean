/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Metric.Convergence.Curvature.TensorConvergence
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.LocalPullback
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.BallImage
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Compactness.Construction

/-!
# Curvature bounds through actual pointed flow convergence

Both subsequences and the actual local pullback maps are retained.
Source curvature bounds may vary with the index and tend to zero.
Only terminal completeness is used to control the maps' spatial images.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Manifold TopologicalSpace DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology ENNReal

universe u uE uH

namespace RicciFlow.Geometry.Compactness

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

/-- A convergent sequence of source curvature bounds passes through the
actual pointed maps and both subsequences to the local flow limit.
The source radius is `r`, the limit radius is `r/2`, and the entire closed
window is retained. No curvature estimate on the limit is assumed. -/
theorem curvature_bound_of_pointed_local_flow_convergence
    {X : PointedRiemannianSeq.{u, uE, uH} I}
    {P : PointedRiemannianManifold.{u, uE, uH} I}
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
    {ψ : ℕ → ℕ} (hψ : StrictMono ψ) {a b B : ℝ} {Bseq : ℕ → ℝ}
    (hB : Tendsto Bseq atTop (𝓝 B))
    (hconv : ∀ A : Set V, IsCompact A → ∀ ε : ℝ, 0 < ε →
      ∃ i0 : ℕ, ∀ i ≥ i0, ∃ hi : N ≤ ψ i, ∀ t ∈ Icc a b,
        metricDerivNormSupOn A 2
          (localPullMetric (h (f (ψ i)) t) (φ (ψ i) hi) (hφ (ψ i) hi))
          (g t) (P.metric.restrictOpen V) < ε)
    (hbound : ∀ᶠ i in atTop, ∀ t ∈ Icc a b, ∀ x : W i,
      (x : (X.obj i).M) ∈ riemannianClosedBallOf (X.obj i).metric (X.obj i).basepoint r →
        curvDerivNorm 0 (h i t) x ≤ Bseq i) :
    ∀ t ∈ Icc a b, ∀ x : V, curvDerivNorm 0 (g t) x ≤ B := by
  have href (i : ℕ) : (C.domain i).referenceMetric = (C.domain i).limitMetric := by
    rw [hcanonical]
    rfl
  have hcapture := F.eventually_image_closed_ball_subset C href hcomplete P.basepoint
    (show 0 ≤ r / 2 by positivity) (by norm_num : (1 : ℝ) < 3 / 2)
  have hNi (i : ℕ) : N ≤ ψ (i + N) :=
    (Nat.le_add_left N i).trans (hψ.id_le (i + N))
  have hsource : Tendsto (fun i => f (ψ (i + N))) atTop atTop :=
    (hf.comp hψ).tendsto_atTop.comp (tendsto_add_atTop_nat N)
  have hmaps : Tendsto (fun i => ψ (i + N)) atTop atTop :=
    hψ.tendsto_atTop.comp (tendsto_add_atTop_nat N)
  intro t ht x
  let G : ℕ → SmoothRiemannianMetric I V := fun i =>
    localPullMetric (h (f (ψ (i + N))) t)
      (φ (ψ (i + N)) (hNi i)) (hφ (ψ (i + N)) (hNi i))
  have hc : MetricCPConvergenceOn {x} 2 G (g t) (P.metric.restrictOpen V) := by
    intro ε hε
    obtain ⟨i0, hi0⟩ := hconv {x} isCompact_singleton ε hε
    refine ⟨i0, fun i hi => ?_⟩
    obtain ⟨hNi', hb⟩ := hi0 (i + N) (hi.trans (Nat.le_add_right i N))
    exact hb t ht
  apply le_of_tendsto_of_tendsto
    (hc.tendsto_curvDerivNorm_zero isCompact_singleton (mem_singleton x)) (hB.comp hsource)
  filter_upwards [hmaps.eventually hcapture, hsource.eventually hbound] with i hi hb
  change curvDerivNorm 0 (localPullMetric _ _ _) x ≤ _
  rw [curvDerivNorm_localPullMetric]
  apply hb t ht (φ (ψ (i + N)) (hNi i) x)
  rw [hmap]
  have hx : (x : P.M) ∈ riemannianClosedBallOf P.metric P.basepoint (r / 2) := by
    have hx := x.property
    change (x : P.M) ∈ (V : Set P.M) at hx
    rw [hV] at hx
    change riemannianEDistOf P.metric P.basepoint x < ENNReal.ofReal (r / 2) at hx
    exact hx.le
  have himg := hi.2 ⟨x, hx, rfl⟩
  have hbase : F.map (ψ (i + N)) P.basepoint = (X.obj (f (ψ (i + N)))).basepoint :=
    F.basepoint_map (ψ (i + N))
  rw [hbase] at himg
  change riemannianEDistOf (X.obj (f (ψ (i + N)))).metric
    (X.obj (f (ψ (i + N)))).basepoint (F.map (ψ (i + N)) x) ≤
      ENNReal.ofReal (3 / 2 * (r / 2)) at himg
  exact himg.trans (ENNReal.ofReal_le_ofReal (by linarith))

/-- A common source curvature coefficient is inherited unchanged through
both actual subsequences on the entire closed time window. -/
theorem curvature_bound_of_pointed_local_flow_convergence_of_uniform_bound
    {X : PointedRiemannianSeq.{u, uE, uH} I}
    {P : PointedRiemannianManifold.{u, uE, uH} I}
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
    {ψ : ℕ → ℕ} (hψ : StrictMono ψ) {a b B : ℝ}
    (hconv : ∀ A : Set V, IsCompact A → ∀ ε : ℝ, 0 < ε →
      ∃ i0 : ℕ, ∀ i ≥ i0, ∃ hi : N ≤ ψ i, ∀ t ∈ Icc a b,
        metricDerivNormSupOn A 2
          (localPullMetric (h (f (ψ i)) t) (φ (ψ i) hi) (hφ (ψ i) hi))
          (g t) (P.metric.restrictOpen V) < ε)
    (hbound : ∀ᶠ i in atTop, ∀ t ∈ Icc a b, ∀ x : W i,
      (x : (X.obj i).M) ∈ riemannianClosedBallOf (X.obj i).metric (X.obj i).basepoint r →
        curvDerivNorm 0 (h i t) x ≤ B) :
    ∀ t ∈ Icc a b, ∀ x : V, curvDerivNorm 0 (g t) x ≤ B := by
  exact curvature_bound_of_pointed_local_flow_convergence hf F C hcanonical hcomplete
    hr V hV W h g N φ hφ hmap hψ tendsto_const_nhds hconv hbound

/-- Vanishing source curvature bounds force zero actual curvature norm in
the local pointed limit, including both closed time faces. This does not
by itself assert a global Euclidean model or completeness of earlier slices. -/
theorem curvature_zero_of_pointed_local_flow_convergence
    {X : PointedRiemannianSeq.{u, uE, uH} I}
    {P : PointedRiemannianManifold.{u, uE, uH} I}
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
    {ψ : ℕ → ℕ} (hψ : StrictMono ψ) {a b : ℝ} {Bseq : ℕ → ℝ}
    (hB : Tendsto Bseq atTop (𝓝 0))
    (hconv : ∀ A : Set V, IsCompact A → ∀ ε : ℝ, 0 < ε →
      ∃ i0 : ℕ, ∀ i ≥ i0, ∃ hi : N ≤ ψ i, ∀ t ∈ Icc a b,
        metricDerivNormSupOn A 2
          (localPullMetric (h (f (ψ i)) t) (φ (ψ i) hi) (hφ (ψ i) hi))
          (g t) (P.metric.restrictOpen V) < ε)
    (hbound : ∀ᶠ i in atTop, ∀ t ∈ Icc a b, ∀ x : W i,
      (x : (X.obj i).M) ∈ riemannianClosedBallOf (X.obj i).metric (X.obj i).basepoint r →
        curvDerivNorm 0 (h i t) x ≤ Bseq i) :
    ∀ t ∈ Icc a b, ∀ x : V, curvDerivNorm 0 (g t) x = 0 := by
  have hb := curvature_bound_of_pointed_local_flow_convergence hf F C hcanonical hcomplete
    hr V hV W h g N φ hφ hmap hψ hB hconv hbound
  intro t ht x
  exact le_antisymm (hb t ht x) (Real.sqrt_nonneg _)

end RicciFlow.Geometry.Compactness
