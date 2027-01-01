/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Compactness.Pointed.CommonSource
import RicciFlow.Geometry.Metric.Convergence.UniformCurvatureBounds
import DifferentialGeometry.Geometry.Metric.Family.Pullback
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.LocalPullback

/-! # Uniform curvature on actual pointed-flow images -/

set_option autoImplicit false
noncomputable section
open Set Filter TopologicalSpace Manifold
open DifferentialGeometry.Geometry.Curvature
open scoped ContDiff Topology
namespace DifferentialGeometry.CheegerGromovCompactness
universe u uP uE uH
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedFlowData.topology PointedFlowData.charted PointedFlowData.smooth
  PointedFlowData.t2 PointedFlowData.sigmaCompact
variable {X : PointedFlowSeq.{u, uE, uH} I}
  {P : PointedRiemannianManifold.{uP, uE, uH} I} {subseq : ℕ → ℕ}

/-- Curvature of the restricted pullback is curvature of the actual target metric. -/
theorem PointedCGHMaps.commonSourceMetric_curvDerivNorm
    (Φ : PointedCGHMaps X P subseq) (V : Opens P.M) (N : ℕ)
    (hV : ∀ j : ℕ, V ≤ sourceOpen Φ (N+j)) (j : ℕ) (t : ℝ) (m : ℕ) (x : V) :
    curvDerivNorm m (Φ.commonSourceMetric V N hV j t) x =
      curvDerivNorm m ((X.term (subseq (N+j))).S.family.metric t) (Φ.map (N+j) x) := by
  have hf : IsLocalDiffeomorph I I ∞ (fun y : V => Φ.map (N+j) y) := by
    exact isLocalDiffeomorph_restrict_open V (fun y =>
      (Φ.partialDiffeomorph (N+j)).isLocalDiffeomorphAt I I ∞ (hV j y.property))
  have heq : Φ.commonSourceMetric V N hV j t =
      localPullMetric ((X.term (subseq (N+j))).S.family.metric t)
        (fun y : V => Φ.map (N+j) y) hf := by
    apply SmoothRiemannianMetric.ext_inner
    intro y v w
    rw [localPullMetric_inner]
    exact Φ.commonSourceMetric_inner V N hV j t y v w
  rw [heq, curvDerivNorm_localPullMetric]

/-- Smooth convergence on the actual source domains bounds target curvature
derivatives on images of compact subsets of a common source. -/
theorem PointedCGHMaps.exists_eventually_curvature_bound_on_common_source
    [I.Boundaryless]
    (Φ : PointedCGHMaps X P subseq) (R : SmoothRiemannianMetric I P.M)
    (G : ℝ → SmoothRiemannianMetric I P.M)
    (hc : SourceSpacetimeConvergenceData Φ (Φ.fixedReferenceMetricData R G))
    {D : RealTimeInterval} (hG : MetricFamilySmoothOn D G)
    (V : Opens P.M) (N : ℕ) (hV : ∀ j : ℕ, V ≤ sourceOpen Φ (N+j))
    {K : Set V} (hK : IsCompact K) (m : ℕ) {a b : ℝ}
    (hwin : Icc a b ⊆ X.D.carrier) (hreg : Icc a b ⊆ D.regular) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ j in atTop, ∀ t ∈ Icc a b, ∀ x ∈ K,
      curvDerivNorm m ((X.term (subseq (N+j))).S.family.metric t) (Φ.map (N+j) x) ≤ C := by
  have hGV : MetricFamilySmoothOn D (fun t => (G t).restrictOpen V) :=
    hG.of_pullback _ Subtype.val contMDiff_subtype_val
      (fun t x v w => by
        rw [mfderiv_subtype_val_apply, mfderiv_subtype_val_apply]
        exact SmoothRiemannianMetric.restrictOpen_inner (G t) V x v w)
  obtain ⟨C, hC, hb⟩ := exists_eventually_uniform_curvDerivNorm_bound hGV hreg
    (R.restrictOpen V) hK m
    (Φ.commonSourceMetric_converges_on_windows R G hc V N hV hK (m+2) hwin)
  refine ⟨C, hC, ?_⟩
  filter_upwards [hb] with j hj
  intro t ht x hx
  rw [← Φ.commonSourceMetric_curvDerivNorm V N hV j t m x]
  exact hj t ht x hx

end DifferentialGeometry.CheegerGromovCompactness
