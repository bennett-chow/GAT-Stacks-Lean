/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.RicciFlow.AncientCompactness
import CheegerColdingNaber.Geometry.RicciFlow.ScalarFlat
import CheegerColdingNaber.Geometry.Convergence.ScalarNoncollapse
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Limit.Metric.ScalarConvergence
import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.LocalCross

/-! # Complete Ricci-flat limits of ancient flows with vanishing scalar curvature -/
noncomputable section
open Set Filter TopologicalSpace
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.CheegerGromovCompactness
open PDE.RicciFlow Geometry.Curvature Integral.Measure
universe u uE uH
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle PointedFlowData.topology
  PointedFlowData.charted PointedFlowData.smooth PointedFlowData.t2
  PointedFlowData.sigmaCompact PointedFlowData.t2TangentBundle

private theorem scalar_zero_of_local_pullback_convergence
    (X : PointedFlowSeq.{u, uE, uH} I)
    {P : PointedRiemannianManifold.{u, uE, uH} I} [PreconnectedSpace P.M]
    {f : ℕ → ℕ} (F : PointedRiemannianConvergenceMaps X.atZero P f)
    (C : MetricConvergenceData F)
    (hC : ∀ i, C.domain i = CanonicalMetricCompactness.canonicalSourceData F i)
    (hcomplete : MetricComplete P) (V : Opens P.M) (N : ℕ)
    (φ : ∀ j, N ≤ j → V → (X.term (f j)).M)
    (hφ : ∀ j (hj : N ≤ j), IsLocalDiffeomorph I I ∞ (φ j hj))
    (hmap : ∀ j (hj : N ≤ j) (z : V), φ j hj z = F.map j z)
    (g : SmoothRiemannianMetric I P.M) (t : ℝ)
    (ψ : ℕ → ℕ) (hψ : StrictMono ψ) (x : V)
    (hconv : ∀ η : ℝ, 0 < η → ∃ j₀ : ℕ, ∀ i ≥ j₀, ∃ hi : N ≤ ψ i,
      metricDerivNormSupOn {x} 2
        (localPullMetric ((X.term (f (ψ i))).S.base.metric t) (φ (ψ i) hi) (hφ (ψ i) hi))
        (g.restrictOpen V) (P.metric.restrictOpen V) < η)
    (hsmall : ∀ R : ℝ, 0 < R → ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
      ∀ y ∈ riemannianClosedBallOf ((X.term (f (ψ i))).S.base.metric 0)
        (X.term (f (ψ i))).basepoint R,
        |metricScalarAt ((X.term (f (ψ i))).S.base.metric t) y| < ε) :
    metricScalarAt g (x : P.M) = 0 := by
  let : SigmaCompactSpace V := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I V.isOpen)
  let gSeq : ℕ → SmoothRiemannianMetric I V := fun i =>
    if hi : N ≤ ψ i then localPullMetric ((X.term (f (ψ i))).S.base.metric t)
      (φ (ψ i) hi) (hφ (ψ i) hi) else P.metric.restrictOpen V
  have hc : MetricCPConvergenceOn {x} 2 gSeq (g.restrictOpen V) (P.metric.restrictOpen V) := by
    intro η hη
    obtain ⟨j₀, hj₀⟩ := hconv η hη
    refine ⟨j₀, fun i hi => ?_⟩
    obtain ⟨hNi, hb⟩ := hj₀ i hi
    simpa only [gSeq, dite_eq_left hNi] using hb
  have hlim := (hc.tendstoUniformlyOn_metricScalarAt isCompact_singleton).tendsto_at
    (mem_singleton x)
  have href : ∀ i, (C.domain i).referenceMetric = (C.domain i).limitMetric := by
    intro i
    rw [hC]
    exact canonicalSourceData_referenceMetric_eq_limitMetric F i
  obtain ⟨R, hR, hcapture⟩ := F.exists_eventually_image_compact_subset_ball C href hcomplete
    (isCompact_singleton (x := (x : P.M)))
  have hz : Tendsto (fun i => metricScalarAt (gSeq i) x) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hψ.tendsto_atTop.eventually_ge_atTop N,
      hψ.tendsto_atTop.eventually hcapture, hsmall R hR ε hε] with i hNi hcap hs
    have hb := hs (F.map (ψ i) x) (hcap.2 (mem_image_of_mem _ (mem_singleton (x : P.M))))
    rw [Real.dist_eq, sub_zero]
    dsimp only [gSeq]
    rw [dite_eq_left hNi, metricScalarAt_localPull, hmap]
    exact hb
  have heq := tendsto_nhds_unique hlim hz
  rwa [metricScalarAt_restrictOpen] at heq

/-- Ancient flows with uniformly vanishing scalar curvature on every bounded
backward cylinder have a complete connected Ricci-flat terminal limit.
Scalar noncollapse passes to the same Euclidean-growth constant in the limit,
so the positive-dimensional limiting manifold is noncompact. -/
theorem PointedFlowSeq.exists_complete_ricci_flat_limit_of_small_scalar
    (X : PointedFlowSeq.{u, uE, uH} I)
    (hcarrier : Iic (0 : ℝ) ⊆ X.D.carrier) (hregular : Iio (0 : ℝ) ⊆ X.D.regular)
    (hcompact : ∀ R : ℝ, 0 < R → ∀ᶠ i in atTop,
      IsCompact (riemannianClosedBallOf ((X.term i).S.base.metric 0) (X.term i).basepoint R))
    (hjets : ∀ R : ℝ, 0 < R → ∀ T : ℝ, 0 < T → ∀ m : ℕ,
      ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ i in atTop,
        ∀ t ∈ Icc (-T) 0, ∀ x ∈ riemannianClosedBallOf
          ((X.term i).S.base.metric 0) (X.term i).basepoint R,
          curvDerivNorm m ((X.term i).S.base.metric t) x ≤ B)
    {κ : ℝ} (hκ : 0 < κ)
    (hnoncollapse : ∀ i (p : (X.term i).M) a, 0 < a →
      (∀ y ∈ riemannianBallOf ((X.term i).S.base.metric 0) p a,
        metricScalarAt ((X.term i).S.base.metric 0) y ≤ (a ^ 2)⁻¹) →
      ENNReal.ofReal (κ * a ^ Module.finrank ℝ E) ≤
        riemannianVolumeMeasure I (X.term i).M ((X.term i).S.base.metric 0)
          (riemannianBallOf ((X.term i).S.base.metric 0) p a))
    (hsmall : ∀ R : ℝ, 0 < R → ∀ T : ℝ, 0 < T → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ i in atTop, ∀ t ∈ Icc (-T) 0,
        ∀ y ∈ riemannianClosedBallOf ((X.term i).S.base.metric 0) (X.term i).basepoint R,
          |metricScalarAt ((X.term i).S.base.metric t) y| < ε) :
    ∃ f : ℕ → ℕ, StrictMono f ∧
      ∃ (P : PointedRiemannianManifold.{u, uE, uH} I)
        (F : PointedRiemannianConvergenceMaps X.atZero P f) (C : MetricConvergenceData F),
        (∀ i, C.domain i = CanonicalMetricCompactness.canonicalSourceData F i) ∧
        MetricComplete P ∧ ConnectedSpace P.M ∧
        (∀ R : ℝ, 0 < R → ∀ᶠ i in atTop,
          riemannianClosedBallOf ((X.term (f i)).S.base.metric 0)
            (X.term (f i)).basepoint R ⊆ F.target i) ∧
        (∀ x : P.M, metricRicciAt P.metric x = 0) ∧
        (∀ x : P.M, metricScalarAt P.metric x = 0) ∧
        (∀ R : ℝ, 0 < R → ENNReal.ofReal (κ * R ^ Module.finrank ℝ E) ≤
          riemannianVolumeMeasure I P.M P.metric (riemannianBallOf P.metric P.basepoint R)) ∧
        ¬ CompactSpace P.M := by
  obtain ⟨f, hf, P, F, C, hC, hPc, hPconn, hcapture,
      V, N, hV, _hN, φ, hφ, hmap, G, hG0, hG, ψ, hψ, hconv⟩ :=
    X.exists_ancient_limit_of_scalar_noncollapse hcarrier hregular hcompact hjets hκ hnoncollapse
  let : ConnectedSpace P.M := hPconn
  have hlocal (k : ℕ) (t : ℝ) (ht : t ∈ Icc (-((k + 1 : ℕ) : ℝ)) 0) (x : V k) :
      metricScalarAt (G t) (x : P.M) = 0 := by
    apply scalar_zero_of_local_pullback_convergence X F C hC hPc (V k) (N k)
      (φ k) (hφ k) (hmap k) (G t) t ψ hψ x
    · intro η hη
      obtain ⟨j₀, hj₀⟩ := hconv k {x} isCompact_singleton 2 η hη
      refine ⟨j₀, fun i hi => ?_⟩
      obtain ⟨hNi, hh⟩ := hj₀ i hi
      exact ⟨hNi, hh t ht⟩
    · intro R hR ε hε
      filter_upwards [(hf.comp hψ).tendsto_atTop.eventually
        (hsmall R hR ((k + 1 : ℕ) : ℝ) (by positivity) ε hε)] with i hi
      exact hi t ht
  have hscalar (t : ℝ) (ht : t ≤ 0) (x : P.M) : metricScalarAt (G t) x = 0 := by
    have hfinite := riemannianEDistOf_ne_top P.metric P.basepoint x
    obtain ⟨k, hk⟩ := exists_nat_gt
      (max (2 * (riemannianEDistOf P.metric P.basepoint x).toReal) (-t))
    have hx : x ∈ (V k : Set P.M) := by
      rw [hV k]
      apply (ENNReal.lt_ofReal_iff_toReal_lt hfinite).mpr
      have hdist := (le_max_left _ _).trans_lt hk
      push_cast
      linarith
    have htime : t ∈ Icc (-((k + 1 : ℕ) : ℝ)) 0 := by
      refine ⟨?_, ht⟩
      have hh := (le_max_right _ _).trans_lt hk
      push_cast
      linarith
    exact hlocal k t htime ⟨x, hx⟩
  have hflat : ∀ x : P.M, metricScalarAt P.metric x = 0 := by
    intro x
    rw [← hG0]
    exact hscalar 0 le_rfl x
  have hRic : ∀ x : P.M, metricRicciAt P.metric x = 0 := by
    let S : SolutionOn (I := I) (M := P.M) (RealTimeInterval.infiniteClosed 0 0 le_rfl) :=
      { base.metric := G }
    intro x
    have hr := S.ricci_eq_zero_on_closure_of_scalar_eq_zero hG isOpen_Iio
      (Subset.refl (Iio 0)) (by
        intro t ht
        rw [closure_Iio] at ht
        change t ≤ 0
        exact ht)
      (fun t ht z => hscalar t ht.le z)
      (show (0 : ℝ) ∈ closure (Iio 0) by
        rw [closure_Iio]
        exact mem_Iic.mpr le_rfl) x
    change metricRicciAt (G 0) x = 0 at hr
    rwa [hG0] at hr
  have hvol (R : ℝ) (hR : 0 < R) : ENNReal.ofReal (κ * R ^ Module.finrank ℝ E) ≤
      riemannianVolumeMeasure I P.M P.metric (riemannianBallOf P.metric P.basepoint R) := by
    exact F.volume_ball_lower_bound_of_scalar_noncollapse C hC hPc hflat κ
      (Module.finrank ℝ E) (fun i => hnoncollapse (f i) (X.term (f i)).basepoint) hR
  exact ⟨f, hf, P, F, C, hC, hPc, hPconn, hcapture, hRic, hflat, hvol,
    P.not_compactSpace_of_volume_ball_lower_bound hκ (NeZero.pos _) hvol⟩

end DifferentialGeometry.CheegerGromovCompactness
