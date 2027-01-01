/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Compactness.Pointed.CommonSource
import RicciFlow.Geometry.Metric.CompactControlBall
import DifferentialGeometry.Geometry.Metric.Family.Continuity
import DifferentialGeometry.Geometry.Metric.Comparison.PartialDiffeomorphDistance
import DifferentialGeometry.Geometry.Metric.Comparison.IntrinsicBallImage

/-! # Geometry produced by pointed smooth convergence

Quadratic bounds use the actual differential of each convergence map. The
comparison metric may differ from the fixed reference used for convergence.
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

/-- Actual pullback quadratic forms are uniformly equivalent to any fixed
comparison metric on a compact space/time set. -/
theorem PointedCGHMaps.exists_eventually_uniform_pullback_quadratic_bounds
    (Φ : PointedCGHMaps X P subseq) (R A : SmoothRiemannianMetric I P.M)
    (G : ℝ → SmoothRiemannianMetric I P.M)
    (hc : SourceSpacetimeConvergenceData Φ (Φ.fixedReferenceMetricData R G))
    {a b : ℝ} (hwin : Icc a b ⊆ X.D.carrier)
    (hG : tensor0SFamilyContinuousOnSet (I := I) (M := P.M) 2 (Icc a b)
      (fun t x => Tensor0SBundle.metricTensorField (G t) x))
    {K : Set P.M} (hK : IsCompact K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ i in atTop, K ⊆ Φ.source i ∧
      ∀ t ∈ Icc a b, ∀ x ∈ K, ∀ v : TangentSpace I x,
        C⁻¹ * A.inner x v v ≤ ((X.term (subseq i)).S.family.metric t).inner
          (Φ.map i x) (mfderiv I I (Φ.map i) x v) (mfderiv I I (Φ.map i) x v) ∧
        ((X.term (subseq i)).S.family.metric t).inner
          (Φ.map i x) (mfderiv I I (Φ.map i) x v) (mfderiv I I (Φ.map i) x v) ≤
          C * A.inner x v v := by
  obtain ⟨V, hKV, _, N, hN⟩ := Φ.exists_common_source_neighborhood hK
  have hV (j : ℕ) : V ≤ sourceOpen Φ (N+j) := fun _ hx => hN j (subset_closure hx)
  let KV : Set V := Subtype.val ⁻¹' K
  have hKv : IsCompact KV :=
    Topology.IsInducing.subtypeVal.isCompact_preimage' hK (by simpa using hKV)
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
  obtain ⟨L, hL, hl⟩ := exists_metric_uniform_equivalent_on_compact
    (fun t => (G t).restrictOpen V) (A.restrictOpen V) isCompact_Icc hKv hGV
  have hq := eventually_quadratic_bounds_on_time_window isCompact_Icc hKv hGV
    (Φ.commonSourceMetric_converges_on_windows R G hc V N hV hKv 0 hwin)
    (by norm_num : (0 : ℝ) < 1/2)
  have he : ∀ᶠ j in atTop, ∀ t ∈ Icc a b,
      MetricUniformEquivalentOn KV (A.restrictOpen V) (Φ.commonSourceMetric V N hV j t) (L*2) := by
    filter_upwards [hq] with j hj
    intro t ht
    apply (hl t ht).trans
    refine ⟨by norm_num, fun x hx v => ?_⟩
    have hh := hj t ht x hx v
    have hn : 0 ≤ ((G t).restrictOpen V).inner x v v := metric_inner_self_nonneg _ x v
    constructor <;> norm_num at * <;> nlinarith [hh.1, hh.2]
  obtain ⟨J, hJ⟩ := eventually_atTop.mp he
  refine ⟨L*2, by linarith, ?_⟩
  filter_upwards [eventually_ge_atTop (N+J)] with i hi
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show N ≤ i by omega)
  refine ⟨fun _ hx => hV j (hKV hx), fun t ht x hx v => ?_⟩
  have hh := (hJ j (by omega) t ht).2 ⟨x, hKV hx⟩ hx v
  have hinner := Φ.commonSourceMetric_inner V N hV j t ⟨x, hKV hx⟩ v v
  rw [mfderiv_restrict_open] at hinner
  change (L*2)⁻¹ * A.inner x v v ≤
    (Φ.commonSourceMetric V N hV j t).inner ⟨x, hKV hx⟩ v v ∧
    (Φ.commonSourceMetric V N hV j t).inner ⟨x, hKV hx⟩ v v ≤
      (L*2)*A.inner x v v at hh
  rw [hinner] at hh
  exact hh

end DifferentialGeometry.CheegerGromovCompactness
