/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Pseudolocality.Compactness.LocalLimitCurvature

/-! # Vanishing local curvature bounds force the actual limit to be flat -/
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

/-- Actual local C2 convergence on the same pointed maps sends source curvature
bounds tending to zero on expanding terminal balls to zero curvature throughout
each retained local slab. No flatness hypothesis is imposed on the limit. -/
theorem local_limit_curvature_zero
    {X : PointedRiemannianSeq.{u, uE, uH} I} {P : PointedRiemannianManifold.{u, uE, uH} I}
    {f : ℕ → ℕ} (hf : StrictMono f) (F : PointedRiemannianConvergenceMaps X P f)
    (C : MetricConvergenceData F)
    (hcanonical : ∀ i, C.domain i = CanonicalMetricCompactness.canonicalSourceData F i)
    (hcomplete : MetricComplete P) {r : ℝ} (hr : 0 < r)
    (V : Opens P.M) (hV : (V : Set P.M) = riemannianBallOf P.metric P.basepoint (r / 2))
    (h : ∀ i, ℝ → SmoothRiemannianMetric I (X.obj i).M)
    (g : ℝ → SmoothRiemannianMetric I V) (N : ℕ)
    (φ : ∀ i, N ≤ i → V → (X.obj (f i)).M)
    (hφ : ∀ i (hi : N ≤ i), IsLocalDiffeomorph I I ∞ (φ i hi))
    (hmap : ∀ i (hi : N ≤ i) (z : V), φ i hi z = F.map i z)
    {a b : ℝ}
    (hconv : ∀ A : Set V, IsCompact A → ∀ ε : ℝ, 0 < ε →
      ∃ i0 : ℕ, ∀ i ≥ i0, ∃ hi : N ≤ i, ∀ t ∈ Icc a b,
        metricDerivNormSupOn A 2 (localPullMetric (h (f i) t) (φ i hi) (hφ i hi))
          (g t) (P.metric.restrictOpen V) < ε)
    (S K : ℕ → ℝ) (hS : Tendsto S atTop atTop) (hK : Tendsto K atTop (𝓝 0))
    (hbound : ∀ i, ∀ t ∈ Icc a b,
      ∀ x ∈ riemannianClosedBallOf (X.obj i).metric (X.obj i).basepoint (S i),
        curvDerivNorm 0 (h i t) x ≤ K i) :
    ∀ t ∈ Icc a b, ∀ x : V, curvDerivNorm 0 (g t) x = 0 := by
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  have href (i : ℕ) : (C.domain i).referenceMetric = (C.domain i).limitMetric := by
    rw [hcanonical]
    rfl
  have hcapture := F.eventually_image_closed_ball_subset C href hcomplete P.basepoint
    (show 0 ≤ r / 2 by positivity) (by norm_num : (1 : ℝ) < 3 / 2)
  intro t ht x
  apply le_antisymm _ (Real.sqrt_nonneg _)
  apply le_of_forall_pos_le_add
  intro ε hε
  have hb : ∀ y : V, curvDerivNorm 0 (g t) y ≤ ε := by
    apply RicciFlow.Geometry.Compactness.curvature_bound_of_eventual_local_pullback_convergence
      (fun i => (X.obj (f i)).M) (fun i => h (f i) t) (g t) (P.metric.restrictOpen V) N φ hφ
      (fun A hA η hη => by
        obtain ⟨i0, hi0⟩ := hconv A hA η hη
        exact ⟨i0, fun i hi => let ⟨hNi, hh⟩ := hi0 i hi; ⟨hNi, hh t ht⟩⟩)
    filter_upwards [hcapture, hf.tendsto_atTop.eventually (hS.eventually_ge_atTop r),
      hf.tendsto_atTop.eventually (hK.eventually (gt_mem_nhds hε))] with i hi hSi hKi hNi y
    apply (hbound (f i) t ht (φ i hNi y) ?_).trans hKi.le
    rw [hmap]
    have hy : (y : P.M) ∈ riemannianClosedBallOf P.metric P.basepoint (r / 2) := by
      have hy := y.property
      change (y : P.M) ∈ (V : Set P.M) at hy
      rw [hV] at hy
      change riemannianEDistOf P.metric P.basepoint y < ENNReal.ofReal (r / 2) at hy
      exact hy.le
    have himg := hi.2 ⟨y, hy, rfl⟩
    have hbase : F.map i P.basepoint = (X.obj (f i)).basepoint := F.basepoint_map i
    rw [hbase] at himg
    change riemannianEDistOf (X.obj (f i)).metric (X.obj (f i)).basepoint (F.map i y) ≤
      ENNReal.ofReal (3 / 2 * (r / 2)) at himg
    exact himg.trans (ENNReal.ofReal_le_ofReal (by linarith))
  rw [zero_add]
  exact hb x

end RicciFlow.Pseudolocality.Compactness
