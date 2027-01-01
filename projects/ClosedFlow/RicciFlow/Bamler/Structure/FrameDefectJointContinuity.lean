/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitChartJetTimeContinuity
import RicciFlow.Geometry.Curvature.Ricci.FamilyRegularity

/-! # (T-2-C-j): the frame defect of jointly smooth families is continuous in time (J727)

Bamler III (arXiv:2009.03243v2, `RF-30-arxiv-2.tex`) Theorem 15.69
(`Thm_limit_from_selfsimilar`, proof second paragraph, l.5607–5614), with Bamler II
(arXiv:2008.09298v2) Theorem 9.12(a), (f).

* `frameDefectTensor_normSq_contMDiffOn` (generic): if `g` and `u` are jointly smooth on
  `J ×ˢ M` (`J` with unique derivatives) and `c` is smooth on `J`, then for any tensor family
  `A_t` agreeing on `J` with `Ric(g_t) + ∇²_{g_t} u_t - c(t) g_t`, the squared tensor norm
  `(t, x) ↦ |A_t|²_{g_t}(x)` is jointly smooth on `J ×ˢ M`. In a chart at `x₀` the components
  are `Ric_{ij} + ∂_i∂_j u - Γ^k_{ij} ∂_k u - c g_{ij}` (`chartRicci_joint_within`,
  `scalarPartial_joint_within`, `chartChristoffelOnE_contDiffOn_of_contMDiffOn`,
  `chartGramMatrix_joint_contMDiffOn`), and `normSq0S_jointContMDiffOn` assembles
  `g^{ia} g^{jb} A_{ij} A_{ab}`.
* (T-2-C-j) `frameDefectJointTimeContinuity : FrameDefectJointTimeContinuityStatement`, proved
  (`thm1569FrameDefect_eq_ofReal_frameNormSq` on `J`).
* (T-2-C) `thm1569ChartFrameDefectTimeContinuity : Thm1569ChartFrameDefectTimeContinuityStatement`,
  proved (`thm1569ChartFrameDefectTimeContinuity_of_joint`, J718).
* (T-2) `thm1569TensorLimitPassage_of_chartBox`: `Thm1569TensorLimitPassageStatement` over
  (T-2-box) `Thm1569TensorChartBoxStatement` alone.

No statement here mentions `hessTensorAt`. No `hstar`, `NashRowOriginalRadius*`, unproved
(g)-type Statement, SC, SC-a, FX, WC1, WC2, PW-*, K′, D, D-K, K1, K1-a,
`LemWeakBckwdsPseudo`, `CurvBall` lemma, `Box216BridgeTransport` (directly),
`Thm1569TensorStatement`, `pointedNashBasicProperties_on_interval`,
`Thm1569PoleNashConvergenceStatement`, `Thm1569PoleTopSingularNullStatement`, CSR, `hDevWA`,
spine box, `d_s|ℛ = d_g` or time-shift invariance is used.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Set Filter Manifold
open scoped ContDiff Topology Manifold BigOperators ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Tensor0SBundle
open RicciFlow.Geometry.Metric.Family
universe u
namespace RicciFlow.Bamler.Structure

section Generic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Second spatial chart partials retain joint smoothness on a time set. -/
private theorem frameDefect_secondPartial_joint_within {J : Set ℝ} (hJ : UniqueDiffOn ℝ J)
    {u : ℝ → M → ℝ}
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry u) (J ×ˢ univ))
    (α : M) (i j : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞
      (fun p : ℝ × E => partialDeriv i (partialDeriv j (scalarOnE (I := I) α (u p.1))) p.2)
      (J ×ˢ interior (extChartAt I α).target) :=
  ((DifferentialGeometry.Analysis.spatialFDeriv_contDiffOn
    (G := fun t y => partialDeriv j (scalarOnE (I := I) α (u t)) y)
    hJ isOpen_interior (scalarPartial_joint_within hJ hu α j)).clm_apply
    (contDiffOn_const (c := chartModelBasis E i))).congr (fun _ _ => rfl)

/-- **Joint smoothness of `|Ric + ∇²u - c g|²_g`.** For `g`, `u` jointly smooth on `J ×ˢ M` and
`c` smooth on `J`, any tensor family `A` agreeing on `J` with `Ric(g_t) + ∇²_{g_t} u_t - c(t) g_t`
has jointly smooth squared norm `|A_t|²_{g_t}(x)` on `J ×ˢ M`. -/
theorem frameDefectTensor_normSq_contMDiffOn [I.Boundaryless] [T2Space M]
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ} (hJ : UniqueDiffOn ℝ J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J ×ˢ univ))
    {u : ℝ → M → ℝ}
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry u) (J ×ˢ univ))
    {c : ℝ → ℝ} (hc : ContDiffOn ℝ ∞ c J)
    (A : ℝ → (x : M) → Tensor0SSpace 2 I x)
    (hA : ∀ t ∈ J, ∀ (x : M) (v w : TangentSpace I x),
      A t x (vec2 v w) = metricRicciAt (g t) x (vec2 v w) + hessFun (g t) (u t) x v w -
        c t * (g t).inner x v w) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => normSq0S (g p.1) p.2 2 (A p.1 p.2)) (J ×ˢ univ) := by
  classical
  apply normSq0S_jointContMDiffOn g A (chartGramMatrix_joint_contMDiffOn g J hg)
  intro α N r hr
  have hus (z : ℝ) (hz : z ∈ J) : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u z) := by
    apply contMDiffOn_univ.mp
    exact hu.curry_right.mono (fun y _ => ⟨hz, mem_univ y⟩)
  let S := J ×ˢ (chartAt H α).source
  have hmap : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ × E) ∞
      (fun q : ℝ × M => (q.1, extChartAt I α q.2)) S :=
    contMDiffOn_fst.prodMk_space (contMDiffOn_extChartAt.comp contMDiffOn_snd
      (fun q hq => hq.2))
  have hmaps : MapsTo (fun q : ℝ × M => (q.1, extChartAt I α q.2)) S
      (J ×ˢ interior (extChartAt I α).target) := by
    intro q hq
    refine ⟨hq.1, ?_⟩
    rw [(isOpen_extChartAt_target (I := I) α).interior_eq]
    apply (extChartAt I α).map_source
    simpa only [extChartAt_source] using hq.2
  -- chart part: `Ric_{ij} + ∂_i∂_j u - Γ^k_{ij} ∂_k u`
  have hcE : ContDiffOn ℝ ∞
      (fun p : ℝ × E => chartRicciTensor (g p.1) α (N 0) (N 1) p.2 +
        (partialDeriv (N 0) (partialDeriv (N 1) (scalarOnE (I := I) α (u p.1))) p.2 -
          ∑ k, chartChristoffel (g p.1) α (N 0) (N 1) k p.2 *
            partialDeriv k (scalarOnE (I := I) α (u p.1)) p.2))
      (J ×ˢ interior (extChartAt I α).target) :=
    (chartRicci_joint_within g hJ hg α (N 0) (N 1)).add
      ((frameDefect_secondPartial_joint_within hJ hu α (N 0) (N 1)).sub
        (ContDiffOn.sum fun k _ =>
          (chartChristoffelOnE_contDiffOn_of_contMDiffOn g hg hJ α (N 0) (N 1) k).mul
            (scalarPartial_joint_within hJ hu α k)))
  have hchart := ((hcE.contMDiffOn.comp hmap hmaps) (r, α)
    ⟨hr, mem_chart_source H α⟩).mono_of_mem_nhdsWithin
    (prodOpen_nhdsWithin (chartAt H α).open_source (mem_chart_source H α) J r)
  -- metric part: `c g_{ij}`
  have hbase : α ∈ (trivializationAt E (TangentSpace I) α).baseSet :=
    FiberBundle.mem_baseSet_trivializationAt' α
  have hgram := (chartGramMatrix_joint_contMDiffOn g J hg α (N 0) (N 1) (r, α)
    ⟨hr, hbase⟩).mono_of_mem_nhdsWithin
    (prodOpen_nhdsWithin (trivializationAt E (TangentSpace I) α).open_baseSet hbase J r)
  have hcr : ContMDiffWithinAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × M => c q.1)
      (J ×ˢ univ) (r, α) :=
    ((hc r hr).contMDiffWithinAt.comp (r, α) contMDiffWithinAt_fst
      (fun q hq => hq.1))
  have hsum := hchart.sub (hcr.mul hgram)
  have heq : ∀ q ∈ S, A q.1 q.2 (fun a => chartBasisVecFiber (I := I) α (N a) q.2) =
      (fun p : ℝ × E => chartRicciTensor (g p.1) α (N 0) (N 1) p.2 +
        (partialDeriv (N 0) (partialDeriv (N 1) (scalarOnE (I := I) α (u p.1))) p.2 -
          ∑ k, chartChristoffel (g p.1) α (N 0) (N 1) k p.2 *
            partialDeriv k (scalarOnE (I := I) α (u p.1)) p.2))
        (q.1, extChartAt I α q.2) -
        c q.1 * chartGramMatrix (g q.1) α q.2 (N 0) (N 1) := by
    intro q hq
    have hslots : (fun a => chartBasisVecFiber (I := I) α (N a) q.2) =
        vec2 (chartBasisVecFiber α (N 0) q.2) (chartBasisVecFiber α (N 1) q.2) := by
      funext a
      fin_cases a <;> rfl
    have hgood : q.2 ∈ chartLeviCivitaGoodSet (I := I) α := by
      rw [chartLeviCivitaGoodSet_eq_extChartAt_source]
      simpa only [extChartAt_source] using hq.2
    rw [hslots, hA q.1 hq.1, metricRicciAt_apply_eq_ricciTensor,
      ricciTensor_chartBasisVec_alpha_eq _ α _ _ hgood,
      hessFun_eq_abstract _ (hus q.1 hq.1),
      chartAlphaMatrixIdentity_holds _ α (hus q.1 hq.1) hq.2, chartGramMatrix_apply]
    rfl
  refine hsum.congr_of_eventuallyEq ?_ (heq (r, α) ⟨hr, mem_chart_source H α⟩)
  filter_upwards [prodOpen_nhdsWithin (chartAt H α).open_source (mem_chart_source H α) J r]
    with q hq
  exact heq q hq

end Generic

section Statement

open DifferentialGeometry.Geometry DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M]

/-- **Model-general (T-2-C-j).** For `J` open, `g`, `u` jointly smooth on `J ×ˢ M` and `c`
smooth on `J`, `t ↦ thm1569FrameDefect (g t) (u t) (c t) p` is continuous on `J`. -/
theorem thm1569FrameDefect_continuousOn_of_joint
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ} (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J ×ˢ univ))
    {u : ℝ → M → ℝ}
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry u) (J ×ˢ univ))
    {c : ℝ → ℝ} (hc : ContDiffOn ℝ ∞ c J) (p : M) :
    ContinuousOn (fun t => thm1569FrameDefect (g t) (u t) (c t) p) J := by
  classical
  have hus : ∀ t ∈ J, ContMDiff I 𝓘(ℝ, ℝ) ∞ (u t) := fun t ht =>
    hu.comp_contMDiff (contMDiff_const.prodMk contMDiff_id) (fun x => ⟨ht, mem_univ x⟩)
  obtain ⟨A, hAt⟩ : ∃ A : ℝ → (x : M) → Tensor0SSpace 2 I x, ∀ t (ht : t ∈ J) (x : M),
      A t x = metricRicciAt (g t) x +
        hessianSec (metricCov (g t)) (metricCov_smooth (g t)) (u t) (hus t ht) x -
        c t • metricTensor0S (g t) x :=
    ⟨fun t x => if ht : t ∈ J then metricRicciAt (g t) x +
      hessianSec (metricCov (g t)) (metricCov_smooth (g t)) (u t) (hus t ht) x -
      c t • metricTensor0S (g t) x else 0, fun t ht x => by simp only [ht, ↓reduceDIte]⟩
  have hA : ∀ t ∈ J, ∀ (x : M) (v w : TangentSpace I x),
      A t x (vec2 v w) = metricRicciAt (g t) x (vec2 v w) + hessFun (g t) (u t) x v w -
        c t * (g t).inner x v w := by
    intro t ht x v w
    rw [hAt t ht x, Tensor0SSpace.sub_apply, Tensor0SSpace.add_apply, Tensor0SSpace.smul_apply,
      hessianSec_metricCov_eq_hessFun, metricTensor0S_apply, smul_eq_mul]
    rfl
  have hN : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × M => normSq0S (g q.1) q.2 2 (A q.1 q.2)) (J ×ˢ univ) :=
    frameDefectTensor_normSq_contMDiffOn (u := u) (c := c) g hJ.uniqueDiffOn hg hu hc A hA
  have hcont : ContinuousOn (fun t => normSq0S (g t) p 2 (A t p)) J :=
    hN.continuousOn.comp (f := fun t : ℝ => (t, p))
      (continuous_id.prodMk continuous_const).continuousOn (fun t ht => ⟨ht, mem_univ _⟩)
  refine (ENNReal.continuous_ofReal.comp_continuousOn hcont).congr fun t ht => ?_
  rw [Function.comp_apply, thm1569FrameDefect_eq_ofReal_frameNormSq (g t) (hus t ht) (c t) p,
    hAt t ht p]
  rfl

/-- **(T-2-C-j) `FrameDefectJointTimeContinuityStatement`, proved.** On `J` the frame defect is
`ofReal |Ric + ∇²u_t - c(t) g_t|²_{g_t}(p)` (`thm1569FrameDefect_eq_ofReal_frameNormSq`), and
that squared norm is jointly smooth on `J ×ˢ M` (`frameDefectTensor_normSq_contMDiffOn`). -/
theorem frameDefectJointTimeContinuity : FrameDefectJointTimeContinuityStatement.{u} := by
  intro d M _ _ _ _ _ g J hJ hg u hu c hc p
  exact thm1569FrameDefect_continuousOn_of_joint g hJ hg hu hc p

/-- **(T-2-C) `Thm1569ChartFrameDefectTimeContinuityStatement`, proved** from (T-2-C-j)
(`thm1569ChartFrameDefectTimeContinuity_of_joint`, J718). -/
theorem thm1569ChartFrameDefectTimeContinuity :
    Thm1569ChartFrameDefectTimeContinuityStatement.{u} :=
  thm1569ChartFrameDefectTimeContinuity_of_joint frameDefectJointTimeContinuity

universe uE in
/-- **(T-2) `Thm1569TensorLimitPassageStatement` over (T-2-box) alone**
(`thm1569TensorLimitPassage_of_box` with (T-2-C) discharged). -/
theorem thm1569TensorLimitPassage_of_chartBox {E : Type uE} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (hbox : Thm1569TensorChartBoxStatement.{u} E) : Thm1569TensorLimitPassageStatement.{u} E :=
  thm1569TensorLimitPassage_of_box hbox thm1569ChartFrameDefectTimeContinuity

end Statement

end RicciFlow.Bamler.Structure
