/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ConeLimitGenHessianCone
import RicciFlow.Bamler.Structure.ConeLimitConeLinkMeasure

/-! # The Einstein link and the cone measure of a dimension-`nl` cone chart layer

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of
`Thm_limit_from_almost_cone`. The mirror of `ConeLimitConeLinkMeasure` over
`SplitStaticLimitGen`: for `m + k + 1 = nl` a cone chart layer `P` identifies
`(0, ∞) × ℝ^k × N` with the warped product `dr² + |dy|² + r² g_N`, and the cone map is an
injective local isometry of this warped product onto an open subset of the limit. Hence the
link is Einstein with `Ric_N = (m - 1) g_N` (the limit is Ricci flat), and the cone measure
with density `r^m (4πτ)^{-nl/2} e^{-W-(r²+|y|²)/(4τ)}` pushes forward to the Gaussian measure.
The warped-product curvature, the flat half-space and the measure helpers of
`ConeLimitConeLinkMeasure` are dimension generic and reused.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology ENNReal BigOperators
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

/-- Euclidean space `ℝ^n`. -/
local notation:max "𝔼" nl:max => EuclideanSpace ℝ (Fin nl)

section Cone

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {n k m : ℕ} {X : ℕ → ClosedUnitRicciSource.{u} E}
  {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ} {t : ℕ → ℝ} {L : SplitStaticLimitGen n k X y t}

/-- The cone metric `dr² + |dy|² + r² g_N` on `(0, ∞) × ℝ^k × N`. -/
def HessianConeChartGen.coneMetric (P : HessianConeChartGen.{u} n k m L) :
    SmoothRiemannianMetric (coneModel k m) (coneHalfSpace k × P.Link) :=
  (coneBaseMetric k).warpedProduct P.linkMetric (coneRadius k) (coneRadius_smooth k)
    (coneRadius_pos k)

/-- The cone map on `(0, ∞) × ℝ^k × N`. -/
def HessianConeChartGen.coneMap (P : HessianConeChartGen.{u} n k m L)
    (q : coneHalfSpace k × P.Link) : L.Limit :=
  P.cone (q.2, (q.1 : ℝ × 𝔼 k))

/-- The cone map read in a link chart. -/
def HessianConeChartGen.chartCone (P : HessianConeChartGen.{u} n k m L)
    (c : OpenPartialHomeomorph P.Link (𝔼 m))
    (z : 𝔼 m × ℝ × 𝔼 k) : L.Limit :=
  P.cone (c.symm z.1, z.2.1, z.2.2)

theorem HessianConeChartGen.hasMFDerivAt_coneCoord (P : HessianConeChartGen.{u} n k m L)
    (q : coneHalfSpace k × P.Link) :
    HasMFDerivAt (coneModel k m) 𝓘(ℝ, 𝔼 m × ℝ × 𝔼 k)
      (coneCoord k (chartAt (𝔼 m) q.2)) q
      (coneCoordDeriv k m (mfderiv (𝓡 m) (𝓡 m) (chartAt (𝔼 m) q.2) q.2)) := by
  have h1 : HasMFDerivAt (coneModel k m) (𝓡 m)
      (fun q' : coneHalfSpace k × P.Link => chartAt (𝔼 m) q.2 q'.2) q
      ((mfderiv (𝓡 m) (𝓡 m) (chartAt (𝔼 m) q.2) q.2).comp
        (ContinuousLinearMap.snd ℝ (ℝ × 𝔼 k) (𝔼 m))) :=
    (mdifferentiableAt_atlas (chart_mem_atlas _ q.2)
      (mem_chart_source _ q.2)).hasMFDerivAt.comp q (hasMFDerivAt_snd q)
  have h2 : HasMFDerivAt (coneModel k m) 𝓘(ℝ, ℝ)
      (fun q' : coneHalfSpace k × P.Link => (q'.1 : ℝ × 𝔼 k).1) q
      ((ContinuousLinearMap.fst ℝ ℝ (𝔼 k)).comp
        (ContinuousLinearMap.fst ℝ (ℝ × 𝔼 k) (𝔼 m))) :=
    (hasMFDerivAt_coneRadius k q.1).comp q (hasMFDerivAt_fst q)
  have h3 : HasMFDerivAt (coneModel k m) 𝓘(ℝ, 𝔼 k)
      (fun q' : coneHalfSpace k × P.Link => (q'.1 : ℝ × 𝔼 k).2) q
      ((ContinuousLinearMap.snd ℝ ℝ (𝔼 k)).comp
        (ContinuousLinearMap.fst ℝ (ℝ × 𝔼 k) (𝔼 m))) :=
    ((hasMFDerivAt_snd (q.1 : ℝ × 𝔼 k)).comp q.1
      (hasMFDerivAt_subtype_val (I := coneBaseModel k) (coneHalfSpace k) q.1)).comp q
      (hasMFDerivAt_fst q)
  have h23 : HasMFDerivAt (coneModel k m) 𝓘(ℝ, ℝ × 𝔼 k)
      (fun q' : coneHalfSpace k × P.Link => (q'.1 : ℝ × 𝔼 k)) q
      (((ContinuousLinearMap.fst ℝ ℝ (𝔼 k)).comp
        (ContinuousLinearMap.fst ℝ (ℝ × 𝔼 k) (𝔼 m))).prod
        ((ContinuousLinearMap.snd ℝ ℝ (𝔼 k)).comp
          (ContinuousLinearMap.fst ℝ (ℝ × 𝔼 k) (𝔼 m)))) :=
    ⟨h2.1.prodMk h3.1, h2.2.prodMk h3.2⟩
  exact ⟨h1.1.prodMk h23.1, h1.2.prodMk h23.2⟩

theorem HessianConeChartGen.coneMap_eventuallyEq (P : HessianConeChartGen.{u} n k m L)
    (q : coneHalfSpace k × P.Link) :
    P.coneMap =ᶠ[𝓝 q]
      P.chartCone (chartAt (𝔼 m) q.2) ∘ coneCoord k (chartAt (𝔼 m) q.2) := by
  have hn : {q' : coneHalfSpace k × P.Link | q'.2 ∈ (chartAt (𝔼 m) q.2).source} ∈ 𝓝 q :=
    continuous_snd.continuousAt.preimage_mem_nhds
      ((chartAt (𝔼 m) q.2).open_source.mem_nhds (mem_chart_source _ q.2))
  filter_upwards [hn] with q' hq'
  simp only [Function.comp_apply, HessianConeChartGen.chartCone, coneCoord,
    HessianConeChartGen.coneMap]
  rw [(chartAt (𝔼 m) q.2).left_inv hq']

theorem HessianConeChartGen.coneCoord_mem (P : HessianConeChartGen.{u} n k m L)
    (q : coneHalfSpace k × P.Link) :
    coneCoord k (chartAt (𝔼 m) q.2) q ∈
      (chartAt (𝔼 m) q.2).target ×ˢ (Ioi (0 : ℝ) ×ˢ (univ : Set (𝔼 k))) :=
  ⟨(chartAt (𝔼 m) q.2).map_source (mem_chart_source _ q.2), q.1.2, trivial⟩

theorem HessianConeChartGen.chartCone_contMDiffAt (P : HessianConeChartGen.{u} n k m L)
    (q : coneHalfSpace k × P.Link) :
    ContMDiffAt 𝓘(ℝ, 𝔼 m × ℝ × 𝔼 k) (𝓡 n) ∞ (P.chartCone (chartAt (𝔼 m) q.2))
      (coneCoord k (chartAt (𝔼 m) q.2) q) := by
  have hopen : IsOpen ((chartAt (𝔼 m) q.2).target ×ˢ (Ioi (0 : ℝ) ×ˢ (univ : Set (𝔼 k)))) :=
    (chartAt (𝔼 m) q.2).open_target.prod (isOpen_Ioi.prod isOpen_univ)
  exact (P.cone_smooth _ (chart_mem_atlas _ q.2)).contMDiffAt
    (hopen.mem_nhds (P.coneCoord_mem q))

theorem HessianConeChartGen.hasMFDerivAt_coneMap (P : HessianConeChartGen.{u} n k m L)
    (q : coneHalfSpace k × P.Link) :
    HasMFDerivAt (coneModel k m) (𝓡 n) P.coneMap q
      ((mfderiv 𝓘(ℝ, 𝔼 m × ℝ × 𝔼 k) (𝓡 n) (P.chartCone (chartAt (𝔼 m) q.2))
        (coneCoord k (chartAt (𝔼 m) q.2) q)).comp
        (coneCoordDeriv k m (mfderiv (𝓡 m) (𝓡 m) (chartAt (𝔼 m) q.2) q.2))) := by
  have hΦ := ((P.chartCone_contMDiffAt q).mdifferentiableAt (by simp)).hasMFDerivAt
  exact (hΦ.comp q (P.hasMFDerivAt_coneCoord q)).congr_of_eventuallyEq_abuse
    (P.coneMap_eventuallyEq q)

theorem HessianConeChartGen.contMDiff_coneMap (P : HessianConeChartGen.{u} n k m L) :
    ContMDiff (coneModel k m) (𝓡 n) ∞ P.coneMap := by
  intro q
  have hκ : ContMDiffAt (coneModel k m) 𝓘(ℝ, 𝔼 m × ℝ × 𝔼 k) ∞
      (coneCoord k (chartAt (𝔼 m) q.2)) q := by
    have h1 : ContMDiffAt (coneModel k m) (𝓡 m) ∞
        (fun q' : coneHalfSpace k × P.Link => chartAt (𝔼 m) q.2 q'.2) q :=
      (contMDiffOn_chart.contMDiffAt ((chartAt (𝔼 m) q.2).open_source.mem_nhds
        (mem_chart_source _ q.2))).comp q contMDiffAt_snd
    have h2 : ContMDiffAt (coneModel k m) 𝓘(ℝ, ℝ) ∞
        (fun q' : coneHalfSpace k × P.Link => (q'.1 : ℝ × 𝔼 k).1) q :=
      ((coneRadius_smooth k) q.1).comp q contMDiffAt_fst
    have h3 : ContMDiffAt (coneModel k m) 𝓘(ℝ, 𝔼 k) ∞
        (fun q' : coneHalfSpace k × P.Link => (q'.1 : ℝ × 𝔼 k).2) q :=
      (contMDiff_snd.comp contMDiff_subtype_val).contMDiffAt.comp q contMDiffAt_fst
    exact h1.prodMk_space (h2.prodMk_space h3)
  exact ((P.chartCone_contMDiffAt q).comp q hκ).congr_of_eventuallyEq
    (P.coneMap_eventuallyEq q)


/-- **The cone map is isometric** for the warped metric `dr² + |dy|² + r² g_N`. -/
theorem HessianConeChartGen.coneMetric_inner (P : HessianConeChartGen.{u} n k m L)
    (q : coneHalfSpace k × P.Link) (V W : TangentSpace (coneModel k m) q) :
    P.coneMetric.inner q V W = L.metric.inner (P.coneMap q)
      (mfderiv (coneModel k m) (𝓡 n) P.coneMap q V)
      (mfderiv (coneModel k m) (𝓡 n) P.coneMap q W) := by
  rw [(P.hasMFDerivAt_coneMap q).mfderiv]
  set c := chartAt (𝔼 m) q.2 with hc
  have hpt : P.chartCone c (coneCoord k c q) = P.coneMap q :=
    ((P.coneMap_eventuallyEq q).eq_of_nhds).symm
  have hiso := P.cone_isometry c (chart_mem_atlas _ q.2) (coneCoord k c q) (P.coneCoord_mem q)
    (coneCoordDeriv k m (mfderiv (𝓡 m) (𝓡 m) c q.2) V)
    (coneCoordDeriv k m (mfderiv (𝓡 m) (𝓡 m) c q.2) W)
  refine Eq.trans ?_ (hiso.symm.trans (inner_congr_point L.metric hpt _ _))
  have hl := link_inner_chart P.linkMetric q.2 V.2 W.2
  change _ = V.1.1 * W.1.1 + (q.1 : ℝ × 𝔼 k).1 ^ 2 * P.linkMetric.inner (c.symm (c q.2))
      (mfderiv (𝓡 m) (𝓡 m) c.symm (c q.2) (mfderiv (𝓡 m) (𝓡 m) c q.2 V.2))
      (mfderiv (𝓡 m) (𝓡 m) c.symm (c q.2) (mfderiv (𝓡 m) (𝓡 m) c q.2 W.2)) +
    inner ℝ V.1.2 W.1.2
  rw [hl]
  simp only [HessianConeChartGen.coneMetric, SmoothRiemannianMetric.warpedProduct_inner,
    coneRadius]
  rw [coneBaseMetric_inner k q.1 V.1 W.1]
  ring

theorem HessianConeChartGen.mfderiv_coneMap_injective (P : HessianConeChartGen.{u} n k m L)
    (q : coneHalfSpace k × P.Link) :
    Function.Injective (mfderiv (coneModel k m) (𝓡 n) P.coneMap q) := by
  intro V W hVW
  by_contra hne
  have hp := P.coneMetric.pos q (V - W) (sub_ne_zero.mpr hne)
  rw [P.coneMetric_inner q] at hp
  have h0 : mfderiv (coneModel k m) (𝓡 n) P.coneMap q (V - W) = 0 := by
    rw [map_sub, hVW, sub_self]
  have hz : L.metric.inner (P.coneMap q) (0 : TangentSpace (𝓡 n) (P.coneMap q)) 0 = 0 := by
    rw [(L.metric.inner (P.coneMap q)).map_zero]
    rfl
  rw [h0, hz] at hp
  exact lt_irrefl _ hp

theorem HessianConeChartGen.isLocalDiffeomorph_coneMap (P : HessianConeChartGen.{u} n k m L)
    (hmk : m + k + 1 = n) : IsLocalDiffeomorph (coneModel k m) (𝓡 n) ∞ P.coneMap :=
  DifferentialGeometry.Topology.Manifold.isLocalDiffeomorph_of_injective_mfderiv P.coneMap
    P.contMDiff_coneMap (fun q => P.mfderiv_coneMap_injective q)
    (by simp only [Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_self]; omega)

theorem HessianConeChartGen.coneMap_injective (P : HessianConeChartGen.{u} n k m L) :
    Function.Injective P.coneMap := by
  intro q q' h
  have := P.cone_injOn (show 0 < (q.1 : ℝ × 𝔼 k).1 from q.1.2)
    (show 0 < (q'.1 : ℝ × 𝔼 k).1 from q'.1.2) h
  exact Prod.ext (Subtype.ext (congrArg Prod.snd this)) (congrArg Prod.fst this)

theorem HessianConeChartGen.range_coneMap (P : HessianConeChartGen.{u} n k m L) :
    range P.coneMap = P.cone '' {p | 0 < p.2.1} := by
  ext z
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨(q.2, (q.1 : ℝ × 𝔼 k)), q.1.2, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨(⟨p.2, hp⟩, p.1), rfl⟩

/-- The cone metric is Ricci flat. -/
theorem HessianConeChartGen.ricciTensor_coneMetric (P : HessianConeChartGen.{u} n k m L)
    (hmk : m + k + 1 = n) (q : coneHalfSpace k × P.Link) (V W : TangentSpace (coneModel k m) q) :
    ricciTensor P.coneMetric q V W = 0 := by
  have hΨ := P.isLocalDiffeomorph_coneMap hmk
  have hG : P.coneMetric = localPullMetric L.metric P.coneMap hΨ :=
    SmoothRiemannianMetric.ext_inner fun q V W => by
      rw [localPullMetric_inner]
      exact P.coneMetric_inner q V W
  rw [hG, ricciTensor_localPullMetric, ← metricRicciAt_apply_eq_ricciTensor, L.ricci_flat]
  rfl

end Cone

section Einstein

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Child 2 (Einstein link), proved.** -/
theorem coneLinkEinsteinGen (n k m : ℕ) : ConeLinkEinsteinStatementGen.{u} E n k m := by
  intro _hdim hmk _hm X y t L P x
  have hric : ∀ v w : TangentSpace (𝓡 m) x,
      ricciTensor P.linkMetric x v w = ((m : ℝ) - 1) * P.linkMetric.inner x v w := by
    intro v w
    let q : coneHalfSpace k × P.Link := (⟨((1 : ℝ), (0 : 𝔼 k)), show (0 : ℝ) < 1 from one_pos⟩, x)
    have h0 := P.ricciTensor_coneMetric hmk q (0, v) (0, w)
    have hw := ricciTensor_warpedProduct_vertical (coneBaseMetric k) P.linkMetric
      (coneRadius k) (coneRadius_smooth k) (coneRadius_pos k) q
      (coneRadius_hessFun k q.1) (coneRadius_gradFun k q.1) v w
    rw [finrank_euclideanSpace_fin] at hw
    have h1 : ricciTensor P.linkMetric x v w - ((m : ℝ) - 1) * P.linkMetric.inner x v w = 0 :=
      hw.symm.trans h0
    linarith
  apply ContinuousMultilinearMap.ext
  intro v
  change _ = ((m : ℝ) - 1) * metricTensor0S P.linkMetric x v
  rw [metricTensor0S_apply]
  have hv : v = vec2 (v 0) (v 1) := by
    funext i
    fin_cases i <;> rfl
  conv_lhs => rw [hv]
  exact (metricRicciAt_apply_eq_ricciTensor P.linkMetric x (v 0) (v 1)).trans (hric _ _)

end Einstein

section ConeVolume

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {n k m : ℕ} {X : ℕ → ClosedUnitRicciSource.{u} E}
  {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ} {t : ℕ → ℝ} {L : SplitStaticLimitGen n k X y t}


/-- **The cone volume formula** `dvol = r^m dvol_N dr dy` on `(0, ∞) × ℝ^k × N`. -/
theorem HessianConeChartGen.map_coneSwap_volume (P : HessianConeChartGen.{u} n k m L) :
    letI : MeasurableSpace P.Link := borel P.Link
    letI : MeasurableSpace (coneHalfSpace k × P.Link) := borel _
    Measure.map (coneSwap k) (riemannianVolumeMeasure (coneModel k m) _ P.coneMetric) =
      (((riemannianVolumeMeasure (𝓡 m) P.Link P.linkMetric).prod
        ((volume : Measure ℝ).prod (volume : Measure (𝔼 k)))).withDensity
          fun p => ENNReal.ofReal (max p.2.1 0 ^ m)).restrict {p | 0 < p.2.1} := by
  let _ : MeasurableSpace P.Link := borel P.Link
  have _ : BorelSpace P.Link := ⟨rfl⟩
  let _ : MeasurableSpace (coneHalfSpace k) := borel _
  have _ : BorelSpace (coneHalfSpace k) := ⟨rfl⟩
  have hσN := riemannianVolumeMeasure_sigmaFinite (I := 𝓡 m) P.linkMetric
  have hσB := riemannianVolumeMeasure_sigmaFinite (I := coneBaseModel k) (coneBaseMetric k)
  have hW := riemannianVolumeMeasure_warpedProduct (coneBaseMetric k) P.linkMetric
    (coneRadius k) (coneRadius_smooth k) (coneRadius_pos k)
  rw [finrank_euclideanSpace_fin] at hW
  have hval : Measurable (Subtype.val : coneHalfSpace k → ℝ × 𝔼 k) :=
    continuous_subtype_val.measurable
  have hg : Measurable fun p : ℝ × 𝔼 k => ENNReal.ofReal (max p.1 0 ^ m) :=
    ((measurable_fst.max measurable_const).pow_const m).ennreal_ofReal
  change @Measure.map _ _ (borel _) _ (coneSwap k) (riemannianVolumeMeasure (coneModel k m) _
    ((coneBaseMetric k).warpedProduct P.linkMetric (coneRadius k) (coneRadius_smooth k)
      (coneRadius_pos k))) = _
  rw [hW, map_cast_measure' (prod_borel_eq_borel_of_model (M := coneHalfSpace k)
    (N := P.Link) (𝓡 m))]
  have hcomp : coneSwap k = (Prod.swap : (ℝ × 𝔼 k) × P.Link → P.Link × ℝ × 𝔼 k) ∘
      Prod.map (Subtype.val : coneHalfSpace k → ℝ × 𝔼 k) id := rfl
  have hw : (fun b : coneHalfSpace k => ENNReal.ofReal (coneRadius k b ^ m)) =
      (fun p : ℝ × 𝔼 k => ENNReal.ofReal (max p.1 0 ^ m)) ∘ Subtype.val := by
    funext b
    simp only [Function.comp_apply, coneRadius,
      max_eq_left (show (0 : ℝ) < (b : ℝ × 𝔼 k).1 from b.2).le]
  rw [hcomp, ← Measure.map_map measurable_swap (hval.prodMap measurable_id),
    ← Measure.map_prod_map _ _ hval measurable_id, Measure.map_id, Measure.prod_swap, hw,
    map_withDensity_comp hval.aemeasurable hg, map_val_coneBaseVolume,
    ← restrict_withDensity (coneHalfSpace k).isOpen.measurableSet]
  conv_lhs => rw [← Measure.restrict_univ (μ := riemannianVolumeMeasure (𝓡 m) P.Link
    P.linkMetric), Measure.prod_restrict, prod_withDensity_right hg]
  have hset : (univ ×ˢ (coneHalfSpace k : Set (ℝ × 𝔼 k))) =
      {p : P.Link × ℝ × 𝔼 k | 0 < p.2.1} := by
    ext p
    simp [coneHalfSpace]
  rw [hset]

end ConeVolume

section ConeMeasure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Child 3 (cone measure), proved.** -/
theorem coneMeasureGen (n k m : ℕ) : ConeMeasureStatementGen.{u} E n k m := by
  intro _hdim hmk X y t L P
  let _ : MeasurableSpace P.Link := borel P.Link
  have _ : BorelSpace P.Link := ⟨rfl⟩
  let _ : MeasurableSpace L.Limit := borel L.Limit
  have _ : BorelSpace L.Limit := ⟨rfl⟩
  have hσN := riemannianVolumeMeasure_sigmaFinite (I := 𝓡 m) P.linkMetric
  have hS : MeasurableSet {p : P.Link × ℝ × 𝔼 k | 0 < p.2.1} :=
    (isOpen_lt continuous_const (continuous_fst.comp continuous_snd)).measurableSet
  set φ : L.Limit → ℝ≥0∞ := fun x =>
    ENNReal.ofReal (heatNormalizationGen n L.age * Real.exp (-L.potential x)) with hφ
  have hφm : Measurable φ :=
    (ENNReal.continuous_ofReal.comp (continuous_const.mul
      (Real.continuous_exp.comp L.potential_smooth.continuous.neg))).measurable
  set ν := (riemannianVolumeMeasure (𝓡 m) P.Link P.linkMetric).prod
    ((volume : Measure ℝ).prod (volume : Measure (𝔼 k))) with hν
  set ρ0 : P.Link × ℝ × 𝔼 k → ℝ≥0∞ := fun p => ENNReal.ofReal (max p.2.1 0 ^ m) with hρ0def
  have hρ0 : Measurable ρ0 :=
    (((measurable_fst.comp measurable_snd).max measurable_const).pow_const m).ennreal_ofReal
  have hcone : AEMeasurable P.cone (ν.restrict {p | 0 < p.2.1}) :=
    P.cone_continuousOn.aemeasurable hS
  have hcone' : AEMeasurable P.cone ((ν.withDensity ρ0).restrict {p | 0 < p.2.1}) :=
    P.cone_continuousOn.aemeasurable hS
  have hdens : (ν.withDensity fun p =>
      ENNReal.ofReal (splitConeDensityGen n m k L.entropy L.age p.2.1 p.2.2)).restrict
        {p | 0 < p.2.1} =
      ((ν.withDensity ρ0).restrict {p | 0 < p.2.1}).withDensity (φ ∘ P.cone) := by
    rw [restrict_withDensity hS, restrict_withDensity hS,
      ← withDensity_mul₀ hρ0.aemeasurable (hφm.comp_aemeasurable hcone)]
    refine withDensity_congr_ae ?_
    filter_upwards [ae_restrict_mem hS] with p hp
    simp only [Pi.mul_apply, Function.comp_apply, hφ, hρ0def, splitConeDensityGen]
    rw [P.cone_potential p hp, ← ENNReal.ofReal_mul (pow_nonneg (le_max_right _ _) _), neg_add']
    congr 1
    ring
  rw [hdens, map_withDensity_comp hcone' hφm]
  have hmap := P.map_coneSwap_volume
  have hswap : @AEMeasurable _ _ _ (borel _) (coneSwap k : coneHalfSpace k × P.Link → _)
      (riemannianVolumeMeasure (coneModel k m) _ P.coneMetric) := by
    let _ : MeasurableSpace (coneHalfSpace k × P.Link) := borel _
    have _ : BorelSpace (coneHalfSpace k × P.Link) := ⟨rfl⟩
    exact (continuous_snd.prodMk
      (continuous_subtype_val.comp continuous_fst)).measurable.aemeasurable
  rw [← hmap] at hcone' ⊢
  rw [AEMeasurable.map_map_of_aemeasurable hcone' hswap]
  have hc : P.cone ∘ coneSwap k = P.coneMap := rfl
  rw [hc, Geometry.Measure.riemannianVolumeMeasure_map_of_injective_local_isometry P.coneMetric
    L.metric P.coneMap (P.isLocalDiffeomorph_coneMap hmk) P.coneMap_injective P.coneMetric_inner,
    P.range_coneMap, restrict_withDensity P.cone_isOpen.measurableSet]

end ConeMeasure

end RicciFlow.Bamler.Structure
