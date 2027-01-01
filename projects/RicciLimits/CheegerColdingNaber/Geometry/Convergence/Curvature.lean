/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.Curvature.Scaling
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.Scaling
import DifferentialGeometry.Geometry.Metric.Convergence.Curvature.TensorConvergence
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.FixedDomain
import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.LocalNorm
import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.Open

/-!
# Curvature normalization survives canonical smooth convergence

Pointwise convergence is derived from actual second metric derivatives on a
fixed open subset of the exhaustion. Curvature norms use the varying metrics.
Normalizing the actual approximating basepoint curvature gives a nonzero limit
curvature tensor. Source: CFSZ arXiv v2, proof of Proposition 7, pp. 6–7.
-/

noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.CheegerGromovCompactness
open Geometry.Curvature Tensor0SBundle
universe u uE uH
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle
variable {X : PointedRiemannianSeq.{u, uE, uH} I}
  {P : PointedRiemannianManifold.{u, uE, uH} I} {phi : ℕ → ℕ}

/-- The actual curvature norm converges at each fixed limit point under the
canonical pullback metrics. No curvature-convergence hypothesis is assumed. -/
theorem PointedRiemannianConvergenceMaps.tendsto_curvatureNorm
    (F : PointedRiemannianConvergenceMaps X P phi) (C : MetricConvergenceData F)
    (hcanonical : ∀ i, C.domain i = CanonicalMetricCompactness.canonicalSourceData F i)
    (x : P.M) :
    Tendsto (fun i => Real.sqrt (normSq0S (X.obj (phi i)).metric (F.map i x) 4
      (metricRm04At (X.obj (phi i)).metric (F.map i x)))) atTop
      (𝓝 (Real.sqrt (normSq0S P.metric x 4 (metricRm04At P.metric x)))) := by
  obtain ⟨N, hN⟩ := F.source_subset (isCompact_singleton (x := x))
  let U : TopologicalSpace.Opens P.M := ⟨F.source N, (F.partialDiffeomorph N).open_source⟩
  have hx : x ∈ U := hN N le_rfl (mem_singleton x)
  let y : U := ⟨x, hx⟩
  have hsource (i : ℕ) : (U : Set P.M) ⊆ (F.partialDiffeomorph (i + N)).source :=
    F.source_exhausts.subset_of_le (Nat.le_add_left N i)
  let f (i : ℕ) : U → (X.obj (phi (i + N))).M := fun z => F.map (i + N) z
  have hf (i : ℕ) : IsLocalDiffeomorph I I ∞ (f i) :=
    isLocalDiffeomorph_restrict_open U fun z =>
      (F.partialDiffeomorph (i + N)).isLocalDiffeomorphAt I I ∞ (hsource i z.property)
  let g (i : ℕ) : SmoothRiemannianMetric I U :=
    localPullMetric (X.obj (phi (i + N))).metric (f i) (hf i)
  have hmetric (i : ℕ) (z : U) (v w : TangentSpace I z) :
      (g i).inner z v w = (X.obj (phi (i + N))).metric.inner (F.map (i + N) z)
        (mfderiv I I (F.map (i + N)) z v) (mfderiv I I (F.map (i + N)) z w) := by
    have hd (a : TangentSpace I z) :
        mfderiv I I (f i) z a = mfderiv I I (F.map (i + N)) (z : P.M) a := by
      have hval := (contMDiff_subtype_val (I := I) (U := U) (n := ∞)).mdifferentiable (by decide) z
      have hF := (F.partialDiffeomorph (i + N)).mdifferentiableAt (by decide) (hsource i z.property)
      exact (mfderiv_comp_apply z hF hval a).trans
        (congrArg (mfderiv I I (F.map (i + N)) (z : P.M)) (mfderiv_subtype_val_apply U z a))
    rw [localPullMetric_inner]
    rw [hd v, hd w]
  have hg := metricCInfConvergenceOnCompacts_of_pointed_pullback
    F C hcanonical U N hsource g hmetric
  have ht := (hg {y} isCompact_singleton 2).tendsto_curvDerivNorm_zero
    isCompact_singleton (mem_singleton y)
  have heq (i : ℕ) : curvDerivNorm 0 (g i) y =
      Real.sqrt (normSq0S (X.obj (phi (i + N))).metric (F.map (i + N) x) 4
        (metricRm04At (X.obj (phi (i + N))).metric (F.map (i + N) x))) := by
    change Real.sqrt (normSq0S (g i) y 4 (metricRm04At (g i) y)) = _
    rw [normSq0S_metricRm04At_localPullMetric]
  simp only [heq, curvDerivNorm_restrictOpen] at ht
  exact (tendsto_add_atTop_iff_nat N).mp ht

/-- Rescaling each original metric by its positive basepoint curvature norm
preserves unit curvature and a nonzero curvature tensor in the smooth limit. -/
theorem PointedRiemannianConvergenceMaps.curvature_normalized_limit_nonflat
    (Q : PointedRiemannianSeq.{u, uE, uH} I) (c : ℕ → ℝ) (hc : ∀ i, 0 < c i)
    (F : PointedRiemannianConvergenceMaps ⟨fun i => (Q.obj i).scaleMetric (c i) (hc i)⟩ P phi)
    (C : MetricConvergenceData F)
    (hcanonical : ∀ i, C.domain i = CanonicalMetricCompactness.canonicalSourceData F i)
    (hnormalize : ∀ i, c i = Real.sqrt (normSq0S (Q.obj i).metric (Q.obj i).basepoint 4
      (metricRm04At (Q.obj i).metric (Q.obj i).basepoint))) :
    Real.sqrt (normSq0S P.metric P.basepoint 4 (metricRm04At P.metric P.basepoint)) = 1 ∧
      metricRm04At P.metric P.basepoint ≠ 0 := by
  have ht := F.tendsto_curvatureNorm C hcanonical P.basepoint
  have heq (i : ℕ) : Real.sqrt
      (normSq0S ((Q.obj (phi i)).scaleMetric (c (phi i)) (hc (phi i))).metric
        (F.map i P.basepoint) 4
        (metricRm04At ((Q.obj (phi i)).scaleMetric (c (phi i)) (hc (phi i))).metric
          (F.map i P.basepoint))) = 1 := by
    change Real.sqrt (normSq0S
      (DifferentialGeometry.scaleMetric (c (phi i)) (hc (phi i)) (Q.obj (phi i)).metric)
      (F.partialDiffeomorph i P.basepoint) 4
      (metricRm04At
        (DifferentialGeometry.scaleMetric (c (phi i)) (hc (phi i)) (Q.obj (phi i)).metric)
        (F.partialDiffeomorph i P.basepoint))) = 1
    rw [F.basepoint_map]
    change Real.sqrt (normSq0S
      (DifferentialGeometry.scaleMetric (c (phi i)) (hc (phi i)) (Q.obj (phi i)).metric)
      (Q.obj (phi i)).basepoint 4
      (metricRm04 (DifferentialGeometry.scaleMetric (c (phi i)) (hc (phi i)) (Q.obj (phi i)).metric)
        (Q.obj (phi i)).basepoint)) = 1
    rw [metricRm_norm_scale]
    rw [metricRm04_apply, ← hnormalize, inv_mul_cancel₀ (hc (phi i)).ne']
  have hone : Real.sqrt
      (normSq0S P.metric P.basepoint 4 (metricRm04At P.metric P.basepoint)) = 1 := by
    simp only [heq] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds
  refine ⟨hone, ?_⟩
  intro hz
  have hzsq := (normSq0S_eq_zero_iff P.metric P.basepoint 4
    (metricRm04At P.metric P.basepoint)).mpr hz
  rw [hzsq, Real.sqrt_zero] at hone
  norm_num at hone
end DifferentialGeometry.CheegerGromovCompactness
