/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedMaps
import DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.Flat
import RicciFlow.Geometry.Metric.Convergence.UniformQuadraticBounds

/-! # Common source domains for pointed flow convergence

All reference metrics are restrictions of one fixed ambient metric. The tail
metrics are restrictions of the actual source pullbacks; no extension outside
an embedding's source is made.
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
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
variable {X : PointedFlowSeq.{u, uE, uH} I}
  {P : PointedRiemannianManifold.{uP, uE, uH} I} {subseq : ℕ → ℕ}

/-- A compact control set has a buffered common source for an entire tail. -/
theorem PointedCGHMaps.exists_common_source_neighborhood
    (Φ : PointedCGHMaps X P subseq) {K : Set P.M} (hK : IsCompact K) :
    ∃ V : Opens P.M, K ⊆ V ∧ IsCompact (closure (V : Set P.M)) ∧
      ∃ N : ℕ, ∀ j : ℕ, closure (V : Set P.M) ⊆ Φ.source (N+j) := by
  let : LocallyCompactSpace P.M := Manifold.locallyCompact_of_finiteDimensional I
  obtain ⟨V, hVo, hKV, hVc⟩ := exists_isOpen_superset_and_isCompact_closure hK
  obtain ⟨N, hN⟩ := Φ.source_subset hVc
  exact ⟨⟨V, hVo⟩, hKV, hVc, N, fun j => hN (N+j) (Nat.le_add_right N j)⟩

/-- Canonical source-domain data with a single fixed ambient reference metric. -/
def PointedCGHMaps.fixedReferenceMetricData
    (Φ : PointedCGHMaps X P subseq) (R : SmoothRiemannianMetric I P.M)
    (G : ℝ → SmoothRiemannianMetric I P.M) (k : ℕ) : SourceDomainMetricData Φ k :=
  SourceDomainMetricData.ofRestrictPullback
    (Geometry.isSigmaCompact_of_isOpen I (Φ.source_open k))
    (fun _ => R.restrictOpen (sourceOpen Φ k)) G

/-- The actual target metric pulled back to a common source of the sequence tail. -/
def PointedCGHMaps.commonSourceMetric
    (Φ : PointedCGHMaps X P subseq) (V : Opens P.M) (N : ℕ)
    (hV : ∀ j : ℕ, V ≤ sourceOpen Φ (N+j)) (j : ℕ) (t : ℝ) :
    SmoothRiemannianMetric I V :=
  let g : SmoothRiemannianMetric I (sourceOpen Φ (N+j)) :=
    (Φ.fixedReferenceMetricData P.metric (fun _ => P.metric) (N+j)).pullbackMetric t
  g.restrictOpenOfSubset (hV j)

/-- The common-source metric is the pullback by the actual convergence map. -/
theorem PointedCGHMaps.commonSourceMetric_inner
    (Φ : PointedCGHMaps X P subseq) (V : Opens P.M) (N : ℕ)
    (hV : ∀ j : ℕ, V ≤ sourceOpen Φ (N+j)) (j : ℕ) (t : ℝ)
    (x : V) (v w : TangentSpace I x) :
    (Φ.commonSourceMetric V N hV j t).inner x v w =
      ((X.term (subseq (N+j))).S.family.metric t).inner (Φ.map (N+j) x)
        (mfderiv I I (fun y : V => Φ.map (N+j) y) x v)
        (mfderiv I I (fun y : V => Φ.map (N+j) y) x w) := by
  let U := sourceOpen Φ (N+j)
  let f : U → (X.term (subseq (N+j))).M := fun y => Φ.map (N+j) y
  have hf : ContMDiff I I ∞ f := by
    intro y
    have hF := (Φ.partialDiffeomorph (N+j)).contMDiffOn_toFun.contMDiffAt
      ((Φ.partialDiffeomorph (N+j)).open_source.mem_nhds y.property)
    exact hF.comp y (contMDiff_subtype_val (I := I) (U := U)).contMDiffAt
  have hinc : ContMDiff I I ∞ (Opens.inclusion (hV j)) := contMDiff_inclusion (hV j)
  have hd : mfderiv I I (fun y : V => Φ.map (N+j) y) x =
      mfderiv I I f (Opens.inclusion (hV j) x) := by
    change mfderiv I I (f ∘ Opens.inclusion (hV j)) x = _
    rw [mfderiv_comp x (hf.mdifferentiableAt (by decide))
      (hinc.mdifferentiableAt (by decide)), mfderiv_opens_incl]
    exact ContinuousLinearMap.comp_id _
  rw [hd]
  exact (Φ.fixedReferenceMetricData P.metric (fun _ => P.metric) (N+j)).pullback_inner
    t (Opens.inclusion (hV j) x) v w

/-- Uniform convergence on the varying sources descends to their common source,
with a single index for the whole compact space/time window and every fixed
spatial derivative order. -/
theorem PointedCGHMaps.commonSourceMetric_converges_on_windows
    (Φ : PointedCGHMaps X P subseq) (R : SmoothRiemannianMetric I P.M)
    (G : ℝ → SmoothRiemannianMetric I P.M)
    (hc : SourceSpacetimeConvergenceData Φ (Φ.fixedReferenceMetricData R G))
    (V : Opens P.M) (N : ℕ) (hV : ∀ j : ℕ, V ≤ sourceOpen Φ (N+j))
    {K : Set V} (hK : IsCompact K) (p : ℕ) {a b : ℝ}
    (hwin : Icc a b ⊆ X.D.carrier) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ t ∈ Icc a b,
      metricDerivNormSupOn K p (Φ.commonSourceMetric V N hV j t)
        ((G t).restrictOpen V) (R.restrictOpen V) < ε := by
  intro ε hε
  have hKi : IsCompact (Subtype.val '' K : Set P.M) := hK.image continuous_subtype_val
  obtain ⟨J, hJ⟩ := hc.converges_on_windows _ hKi p a b hwin (ε/2) (by positivity)
  filter_upwards [eventually_ge_atTop J] with j hj
  intro t ht
  have hNj : J ≤ N+j := hj.trans (Nat.le_add_left j N)
  have hh := (hJ (N+j) hNj).2 t ht
  let U := sourceOpen Φ (N+j)
  let gS : SmoothRiemannianMetric I U :=
    (Φ.fixedReferenceMetricData R G (N+j)).pullbackMetric t
  let : SigmaCompactSpace U :=
    isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I (Φ.source_open (N+j)))
  have hKs : IsCompact ((Subtype.val : U → P.M) ⁻¹' (Subtype.val '' K)) :=
    sourceCompactSet_isCompact Φ (N+j) hKi (hJ (N+j) hNj).1
  change metricDerivNormSupOn _ p gS ((G t).restrictOpen U)
    (R.restrictOpen U) < ε/2 at hh
  apply lt_of_le_of_lt (metricDerivNormSupOn_le_of_forall K p _ _ _
    (ε/2) (by positivity) ?_) (by linarith)
  intro q hq x hx
  have heq : metricDerivNorm q (Φ.commonSourceMetric V N hV j t)
      ((G t).restrictOpen V) (R.restrictOpen V) x =
      metricDerivNorm q gS ((G t).restrictOpen U) (R.restrictOpen U)
        (Opens.inclusion (hV j) x) := by
    change metricDerivNorm q
      (gS.restrictOpenOfSubset (hV j))
      ((G t).restrictOpen V) (R.restrictOpen V) x = _
    rw [← SmoothRiemannianMetric.restrictOpen_flat (G t) (hV j),
      ← SmoothRiemannianMetric.restrictOpen_flat R (hV j)]
    exact metricDerivNorm_flat (hV j) _ _ _ q x
  rw [heq]
  have hxS : Opens.inclusion (hV j) x ∈
      (Subtype.val : U → P.M) ⁻¹' (Subtype.val '' K) := ⟨x, hx, rfl⟩
  exact (derivNorm_le_sup hKs hq gS _ _ hxS).trans hh.le

/-- The common source receives one metric equivalence constant for every time
in the compact window and every sufficiently late sequence index. -/
theorem PointedCGHMaps.commonSourceMetric_uniform_equivalence
    (Φ : PointedCGHMaps X P subseq) (R : SmoothRiemannianMetric I P.M)
    (G : ℝ → SmoothRiemannianMetric I P.M)
    (hc : SourceSpacetimeConvergenceData Φ (Φ.fixedReferenceMetricData R G))
    (V : Opens P.M) (N : ℕ) (hV : ∀ j : ℕ, V ≤ sourceOpen Φ (N+j))
    {K : Set V} (hK : IsCompact K) {a b : ℝ} (hwin : Icc a b ⊆ X.D.carrier)
    (hG : tensor0SFamilyContinuousOnSet (I := I) (M := V) 2 (Icc a b)
      (fun t x => Tensor0SBundle.metricTensorField ((G t).restrictOpen V) x)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ j in atTop, ∀ t ∈ Icc a b,
      MetricUniformEquivalentOn K (R.restrictOpen V) (Φ.commonSourceMetric V N hV j t) C :=
  exists_eventually_uniform_metric_equivalence isCompact_Icc hK hG
    (Φ.commonSourceMetric_converges_on_windows R G hc V N hV hK 0 hwin)

end DifferentialGeometry.CheegerGromovCompactness
