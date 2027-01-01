/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Compactness.Pointed.UniformGeometry

/-! # Uniform target distances on compact source sets

Completing an auxiliary source metric supplies a compact control ball for the
connecting curves. The original source metric need not be complete.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open scoped ContDiff Topology
namespace DifferentialGeometry.CheegerGromovCompactness
universe u uP uE uH
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle
  PointedFlowData.topology PointedFlowData.charted PointedFlowData.smooth
  PointedFlowData.t2 PointedFlowData.sigmaCompact
variable {X : PointedFlowSeq.{u, uE, uH} I}
  {P : PointedRiemannianManifold.{uP, uE, uH} I} {subseq : ℕ → ℕ}

/-- Pointed smooth convergence gives a uniform ambient distance bound for all
images of a compact source set and every time in the compact window. -/
theorem PointedCGHMaps.exists_eventually_uniform_distance_bound
    [PreconnectedSpace P.M]
    (Φ : PointedCGHMaps X P subseq) (R : SmoothRiemannianMetric I P.M)
    (G : ℝ → SmoothRiemannianMetric I P.M)
    (hc : SourceSpacetimeConvergenceData Φ (Φ.fixedReferenceMetricData R G))
    {a b : ℝ} (hwin : Icc a b ⊆ X.D.carrier)
    (hG : tensor0SFamilyContinuousOnSet (I := I) (M := P.M) 2 (Icc a b)
      (fun t x => Tensor0SBundle.metricTensorField (G t) x))
    {K : Set P.M} (hK : IsCompact K) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ i in atTop, ∀ t ∈ Icc a b, ∀ x ∈ K,
      riemannianEDistOf ((X.term (subseq i)).S.family.metric t)
        (X.term (subseq i)).basepoint (Φ.map i x) ≤ ENNReal.ofReal L := by
  obtain ⟨A, r, _, hr, hKr, hcompact⟩ :=
    exists_complete_metric_compact_control_ball R P.basepoint hK
  obtain ⟨C, hC, hb⟩ :=
    Φ.exists_eventually_uniform_pullback_quadratic_bounds R A G hc hwin hG hcompact
  refine ⟨C*(r+1), by positivity, ?_⟩
  filter_upwards [hb] with i hi
  intro t ht x hx
  have hupper (z : P.M) (hz : z ∈ riemannianClosedBallOf A P.basepoint (r+1))
      (v : TangentSpace I z) :
      ((X.term (subseq i)).S.family.metric t).inner (Φ.map i z)
        (mfderiv I I (Φ.map i) z v) (mfderiv I I (Φ.map i) z v) ≤ C ^ 2 * A.inner z v v :=
    ((hi.2 t ht z hz v).2).trans
      (mul_le_mul_of_nonneg_right (by nlinarith : C ≤ C ^ 2) (metric_inner_self_nonneg A z v))
  have hdx : riemannianEDistOf A P.basepoint x < ENNReal.ofReal (r+1) :=
    (hKr hx).trans_le (ENNReal.ofReal_le_ofReal (by linarith))
  have hd := edistOf_map_le_of_metric_upper_on_ball A
    ((X.term (subseq i)).S.family.metric t) (Φ.partialDiffeomorph i) P.basepoint x
    (by linarith : 0 < r+1) (by linarith : 0 < C) hi.1 hupper hdx
  change riemannianEDistOf ((X.term (subseq i)).S.family.metric t)
    (Φ.map i P.basepoint) (Φ.map i x) ≤ _ at hd
  have hbase : Φ.map i P.basepoint = (X.term (subseq i)).basepoint := Φ.basepoint_map i
  rw [hbase] at hd
  exact hd.trans (by
    rw [ENNReal.ofReal_mul (by linarith : 0 ≤ C)]
    exact mul_le_mul_right hdx.le _)

end DifferentialGeometry.CheegerGromovCompactness
