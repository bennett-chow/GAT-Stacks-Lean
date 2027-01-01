/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Compactness.Pointed.CommonSource
import RicciFlow.Geometry.Metric.Convergence.UniformCurvatureEndpoints
import RicciFlow.Geometry.Compactness.Pointed.CollarGeometry
import RicciFlow.Analysis.Heat.Evolving.KernelContract
import RicciFlow.Geometry.Metric.Family.Extension
import DifferentialGeometry.Geometry.Flow.RicciFlow.Extension.Regularity
import DifferentialGeometry.Geometry.Metric.Family.Pullback
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.LocalPullback

/-! # Curvature bounds through the included final slice

One fixed closed approximating flow supplies endpoint jet bounds. Uniform
convergence transfers these bounds to the tail on the actual common source.
-/

set_option autoImplicit false
noncomputable section
open Set Filter TopologicalSpace Manifold
open DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.Evolving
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

/-- Actual common-source pullbacks inherit smooth time extensions from the
closed target manifolds. The limit source need not be compact. -/
theorem PointedCGHMaps.commonSourceMetric_has_smooth_extensions
    [∀ i, CompactSpace (X.term (subseq i)).M]
    (Φ : PointedCGHMaps X P subseq) {a b : ℝ} (hab : a ≤ b)
    (hg : ∀ i, MetricFamilyLocallySmoothOn (X.term (subseq i)).S.family.metric a b)
    (V : Opens P.M) (N : ℕ) (hV : ∀ j : ℕ, V ≤ sourceOpen Φ (N+j)) (j : ℕ) :
    ∃ (D : RealTimeInterval) (F : ℝ → SmoothRiemannianMetric I V),
      MetricFamilySmoothOn D F ∧ Icc a b ⊆ D.regular ∧
      ∀ t ∈ Icc a b, F t = Φ.commonSourceMetric V N hV j t := by
  obtain ⟨ε, hε, F, hF, heq⟩ :=
    DifferentialGeometry.Geometry.Riemannian.exists_contMDiffOn_metric_family_extension
      a b hab (X.term (subseq (N+j))).S.family.metric (hg (N+j))
  let D := RealTimeInterval.openInterval (a-ε) (b+ε) a ⟨by linarith, by linarith⟩
  have hFS : MetricFamilySmoothOn D F := metricFamilySmoothOn_of_contMDiffOn D F hF
  have hf : IsLocalDiffeomorph I I ∞ (fun y : V => Φ.map (N+j) y) :=
    isLocalDiffeomorph_restrict_open V (fun y =>
      (Φ.partialDiffeomorph (N+j)).isLocalDiffeomorphAt I I ∞ (hV j y.property))
  let F' := fun t => localPullMetric (F t) (fun y : V => Φ.map (N+j) y) hf
  refine ⟨D, F', hFS.of_pullback F' _ hf.contMDiff ?_, ?_, ?_⟩
  · intro t x v w
    exact localPullMetric_inner (F t) _ hf x v w
  · intro t ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · intro t ht
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    rw [Φ.commonSourceMetric_inner, localPullMetric_inner, heq t ht]

/-- Uniform curvature through both endpoints of the actual closed target slab,
derived from convergence and local endpoint smoothness of each closed target. -/
theorem PointedCGHMaps.exists_eventually_curvature_bound_on_common_source_endpoints
    [I.Boundaryless] [∀ i, CompactSpace (X.term (subseq i)).M]
    (Φ : PointedCGHMaps X P subseq) (R : SmoothRiemannianMetric I P.M)
    (G : ℝ → SmoothRiemannianMetric I P.M)
    (hc : SourceSpacetimeConvergenceData Φ (Φ.fixedReferenceMetricData R G))
    {a b : ℝ} (hab : a ≤ b)
    (hg : ∀ i, MetricFamilyLocallySmoothOn (X.term (subseq i)).S.family.metric a b)
    (V : Opens P.M) (N : ℕ) (hV : ∀ j : ℕ, V ≤ sourceOpen Φ (N+j))
    {K : Set V} (hK : IsCompact K) (m : ℕ) (hwin : Icc a b ⊆ X.D.carrier)
    (hG : tensor0SFamilyContinuousOnSet (I := I) (M := P.M) 2 (Icc a b)
      (fun t x => Tensor0SBundle.metricTensorField (G t) x)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ j in atTop, ∀ t ∈ Icc a b, ∀ x ∈ K,
      curvDerivNorm m ((X.term (subseq (N+j))).S.family.metric t) (Φ.map (N+j) x) ≤ C := by
  have hGV : tensor0SFamilyContinuousOnSet (I := I) (M := V) 2 (Icc a b)
      (fun t x => Tensor0SBundle.metricTensorField ((G t).restrictOpen V) x) := by
    apply tensor0SFamilyContinuousOnSet.congr (hG.restrictOpen _ V)
    intro t _ x
    ext slots
    change (G t).inner x
      (mfderiv I I (Subtype.val : V → P.M) x (slots 0))
      (mfderiv I I (Subtype.val : V → P.M) x (slots 1)) =
      ((G t).restrictOpen V).inner x (slots 0) (slots 1)
    rw [mfderiv_subtype_val_apply, mfderiv_subtype_val_apply,
      SmoothRiemannianMetric.restrictOpen_inner]
  obtain ⟨C, hC, hb⟩ := exists_eventually_uniform_curvDerivNorm_bound_of_extensions hGV
    (R.restrictOpen V) hK m (Φ.commonSourceMetric_has_smooth_extensions hab hg V N hV)
    (Φ.commonSourceMetric_converges_on_windows R G hc V N hV hK (m+2) hwin)
  refine ⟨C, hC, ?_⟩
  filter_upwards [hb] with j hj
  intro t ht x hx
  rw [← Φ.commonSourceMetric_curvDerivNorm V N hV j t m x]
  exact hj t ht x hx

/-- Actual target curvature on images of compact source sets, with the included
final slice and without requiring a time extension of the limit collar. -/
theorem PointedCGHMaps.exists_eventually_curvature_bound_on_compact_endpoints
    [I.Boundaryless] [∀ i, CompactSpace (X.term (subseq i)).M]
    (Φ : PointedCGHMaps X P subseq) (R : SmoothRiemannianMetric I P.M)
    (G : ℝ → SmoothRiemannianMetric I P.M)
    (hc : SourceSpacetimeConvergenceData Φ (Φ.fixedReferenceMetricData R G))
    {a b : ℝ} (hab : a ≤ b)
    (hg : ∀ i, MetricFamilyLocallySmoothOn (X.term (subseq i)).S.family.metric a b)
    {K : Set P.M} (hK : IsCompact K) (m : ℕ) (hwin : Icc a b ⊆ X.D.carrier)
    (hG : tensor0SFamilyContinuousOnSet (I := I) (M := P.M) 2 (Icc a b)
      (fun t x => Tensor0SBundle.metricTensorField (G t) x)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in atTop, ∀ t ∈ Icc a b, ∀ x ∈ K,
      curvDerivNorm m ((X.term (subseq i)).S.family.metric t) (Φ.map i x) ≤ C := by
  obtain ⟨V, hKV, _, N, hN⟩ := Φ.exists_common_source_neighborhood hK
  have hV (j : ℕ) : V ≤ sourceOpen Φ (N+j) := fun _ hx => hN j (subset_closure hx)
  have hKv : IsCompact ((Subtype.val : V → P.M) ⁻¹' K) :=
    Topology.IsInducing.subtypeVal.isCompact_preimage' hK (by simpa using hKV)
  obtain ⟨C, hC, hb⟩ := Φ.exists_eventually_curvature_bound_on_common_source_endpoints
    R G hc hab hg V N hV hKv m hwin hG
  obtain ⟨J, hJ⟩ := eventually_atTop.mp hb
  refine ⟨C, hC, ?_⟩
  filter_upwards [eventually_ge_atTop (N+J)] with i hi
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show N ≤ i by omega)
  intro t ht x hx
  exact hJ j (by omega) t ht ⟨x, hKV hx⟩ hx

/-- Uniform curvature on an actual ambient final-time ball throughout the
closed window, from pointed convergence of closed locally smooth flows. -/
theorem PointedCGHMaps.exists_eventually_curvature_bound_on_terminal_ball_endpoints
    [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [PreconnectedSpace P.M]
    [∀ i, CompactSpace (X.term (subseq i)).M]
    (Φ : PointedCGHMaps X P subseq) (R : SmoothRiemannianMetric I P.M)
    (G : ℝ → SmoothRiemannianMetric I P.M)
    (hc : SourceSpacetimeConvergenceData Φ (Φ.fixedReferenceMetricData R G))
    {a b : ℝ} (hab : a ≤ b)
    (hg : ∀ i, MetricFamilyLocallySmoothOn (X.term (subseq i)).S.family.metric a b)
    (hwin : Icc a b ⊆ X.D.carrier)
    (hG : tensor0SFamilyContinuousOnSet (I := I) (M := P.M) 2 (Icc a b)
      (fun t x => Tensor0SBundle.metricTensorField (G t) x)) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ᶠ i in atTop, ∀ t ∈ Icc a b,
      ∀ y ∈ riemannianBallOf ((X.term (subseq i)).S.family.metric b)
        (X.term (subseq i)).basepoint r,
          curvDerivNorm 0 ((X.term (subseq i)).S.family.metric t) y ≤ C := by
  obtain ⟨K, r, hK, hr, hcover⟩ :=
    Φ.exists_eventually_ambient_terminal_ball_coverage R G hc hab hwin hG
  obtain ⟨C, hC, hb⟩ :=
    Φ.exists_eventually_curvature_bound_on_compact_endpoints R G hc hab hg hK 0 hwin hG
  refine ⟨r, C, hr, hC, ?_⟩
  filter_upwards [hcover, hb] with i hi hbi
  intro t ht y hy
  obtain ⟨x, hx, rfl⟩ := hi hy
  exact hbi t ht x hx

end DifferentialGeometry.CheegerGromovCompactness
