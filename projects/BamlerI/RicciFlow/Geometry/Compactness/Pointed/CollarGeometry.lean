/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Compactness.Pointed.UniformDistance
import RicciFlow.Geometry.Compactness.Pointed.UniformCurvature

/-! # Ambient geometry on a converging collar

The target ball is taken in the actual final-time ambient metric. Its points
are captured inside an image of one compact source control set.
-/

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
  PointedRiemannianManifold.t2TangentBundle
  PointedFlowData.topology PointedFlowData.charted PointedFlowData.smooth
  PointedFlowData.t2 PointedFlowData.sigmaCompact
variable {X : PointedFlowSeq.{u, uE, uH} I}
  {P : PointedRiemannianManifold.{uP, uE, uH} I} {subseq : ℕ → ℕ}

/-- Curvature derivative bounds on actual images of any compact source set. -/
theorem PointedCGHMaps.exists_eventually_curvature_bound_on_compact
    [I.Boundaryless]
    (Φ : PointedCGHMaps X P subseq) (R : SmoothRiemannianMetric I P.M)
    (G : ℝ → SmoothRiemannianMetric I P.M)
    (hc : SourceSpacetimeConvergenceData Φ (Φ.fixedReferenceMetricData R G))
    {D : RealTimeInterval} (hG : MetricFamilySmoothOn D G)
    {K : Set P.M} (hK : IsCompact K) (m : ℕ) {a b : ℝ}
    (hwin : Icc a b ⊆ X.D.carrier) (hreg : Icc a b ⊆ D.regular) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in atTop, ∀ t ∈ Icc a b, ∀ x ∈ K,
      curvDerivNorm m ((X.term (subseq i)).S.family.metric t) (Φ.map i x) ≤ C := by
  obtain ⟨V, hKV, _, N, hN⟩ := Φ.exists_common_source_neighborhood hK
  have hV (j : ℕ) : V ≤ sourceOpen Φ (N+j) := fun _ hx => hN j (subset_closure hx)
  have hKv : IsCompact ((Subtype.val : V → P.M) ⁻¹' K) :=
    Topology.IsInducing.subtypeVal.isCompact_preimage' hK (by simpa using hKV)
  obtain ⟨C, hC, hb⟩ := Φ.exists_eventually_curvature_bound_on_common_source R G hc hG
    V N hV hKv m hwin hreg
  obtain ⟨J, hJ⟩ := eventually_atTop.mp hb
  refine ⟨C, hC, ?_⟩
  filter_upwards [eventually_ge_atTop (N+J)] with i hi
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show N ≤ i by omega)
  intro t ht x hx
  exact hJ j (by omega) t ht ⟨x, hKV hx⟩ hx

/-- A uniformly positive-radius ambient final-time ball lies in the image of
one compact source set for every sufficiently late flow. -/
theorem PointedCGHMaps.exists_eventually_ambient_terminal_ball_coverage
    [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [PreconnectedSpace P.M]
    (Φ : PointedCGHMaps X P subseq) (R : SmoothRiemannianMetric I P.M)
    (G : ℝ → SmoothRiemannianMetric I P.M)
    (hc : SourceSpacetimeConvergenceData Φ (Φ.fixedReferenceMetricData R G))
    {a b : ℝ} (hab : a ≤ b) (hwin : Icc a b ⊆ X.D.carrier)
    (hG : tensor0SFamilyContinuousOnSet (I := I) (M := P.M) 2 (Icc a b)
      (fun t x => Tensor0SBundle.metricTensorField (G t) x)) :
    ∃ (K : Set P.M) (r : ℝ), IsCompact K ∧ 0 < r ∧ ∀ᶠ i in atTop,
      riemannianBallOf ((X.term (subseq i)).S.family.metric b)
        (X.term (subseq i)).basepoint r ⊆ Φ.map i '' K := by
  let : MetrizableSpace P.M := Manifold.metrizableSpace I P.M
  let : T3Space P.M := inferInstance
  obtain ⟨A, s, _, hs, _, hcompact⟩ :=
    exists_complete_metric_compact_control_ball R P.basepoint
      (K := {P.basepoint}) isCompact_singleton
  obtain ⟨C, hC, hb⟩ :=
    Φ.exists_eventually_uniform_pullback_quadratic_bounds R A G hc hwin hG hcompact
  refine ⟨riemannianClosedBallOf A P.basepoint (s+1), 1/(C+1), hcompact, by positivity, ?_⟩
  filter_upwards [hb] with i hi
  let : MetrizableSpace (X.term (subseq i)).M := Manifold.metrizableSpace I _
  let : T3Space (X.term (subseq i)).M := inferInstance
  have hCp : 0 < C := by linarith
  have hlower (z : P.M) (hz : z ∈ riemannianClosedBallOf A P.basepoint (s+1))
      (v : TangentSpace I z) :
      A.inner z v v ≤ C ^ 2 * ((X.term (subseq i)).S.family.metric b).inner
        (Φ.map i z) (mfderiv I I (Φ.map i) z v) (mfderiv I I (Φ.map i) z v) := by
    have h := mul_le_mul_of_nonneg_left (hi.2 b ⟨hab, le_rfl⟩ z hz v).1 hCp.le
    rw [← mul_assoc, mul_inv_cancel₀ hCp.ne', one_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by nlinarith : C ≤ C ^ 2)
      (metric_inner_self_nonneg _ _ _))
  have hx : P.basepoint ∈ riemannianBallOf A P.basepoint 1 := by
    change riemannianEDistOf A P.basepoint P.basepoint < ENNReal.ofReal 1
    rw [riemannianEDistOf_self]
    norm_num
  have hmargin : C*(1/(C+1))+1 < s+1 := by
    have hsmall : C/(C+1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    simpa only [mul_one_div] using (show C/(C+1)+1 < s+1 by linarith)
  have h := DifferentialGeometry.PartialDiffeomorph.riemannianBallOf_subset_image_of_metric_lower
    A ((X.term (subseq i)).S.family.metric b) (Φ.partialDiffeomorph i) hCp.le
    hcompact hi.1 hlower hx hmargin
  have hbase : Φ.map i P.basepoint = (X.term (subseq i)).basepoint := Φ.basepoint_map i
  change riemannianBallOf ((X.term (subseq i)).S.family.metric b)
    (Φ.map i P.basepoint) (1/(C+1)) ⊆ Φ.map i '' _ at h
  rwa [hbase] at h

/-- Uniform curvature on actual ambient final-time balls, throughout the window. -/
theorem PointedCGHMaps.exists_eventually_curvature_bound_on_terminal_ball
    [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [PreconnectedSpace P.M]
    (Φ : PointedCGHMaps X P subseq) (R : SmoothRiemannianMetric I P.M)
    (G : ℝ → SmoothRiemannianMetric I P.M)
    (hc : SourceSpacetimeConvergenceData Φ (Φ.fixedReferenceMetricData R G))
    {D : RealTimeInterval} (hG : MetricFamilySmoothOn D G)
    {a b : ℝ} (hab : a ≤ b) (hwin : Icc a b ⊆ X.D.carrier) (hreg : Icc a b ⊆ D.regular) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ᶠ i in atTop, ∀ t ∈ Icc a b,
      ∀ y ∈ riemannianBallOf ((X.term (subseq i)).S.family.metric b)
        (X.term (subseq i)).basepoint r,
          curvDerivNorm 0 ((X.term (subseq i)).S.family.metric t) y ≤ C := by
  have hcont := metricTensor_cont_restrict_of_metricFamilySmoothOn G hG
    (fun _ ht => D.regular_subset (hreg ht))
  obtain ⟨K, r, hK, hr, hcover⟩ :=
    Φ.exists_eventually_ambient_terminal_ball_coverage R G hc hab hwin hcont
  obtain ⟨C, hC, hb⟩ := Φ.exists_eventually_curvature_bound_on_compact R G hc hG hK 0 hwin hreg
  refine ⟨r, C, hr, hC, ?_⟩
  filter_upwards [hcover, hb] with i hi hbi
  intro t ht y hy
  obtain ⟨x, hx, rfl⟩ := hi hy
  exact hbi t ht x hx

end DifferentialGeometry.CheegerGromovCompactness
