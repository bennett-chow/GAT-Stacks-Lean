/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.CenteredPotentialExtraction
import RicciFlow.VolumeDichotomy.CenteredLimitScalarGerm
import RicciFlow.VolumeDichotomy.CenteredLimitGradientValues
import RicciFlow.VolumeDichotomy.CenteredChartGradientLength
import RicciFlow.VolumeDichotomy.CenteredChartHessian
import RicciFlow.VolumeDichotomy.CenteredLimitFlowDual
import RicciFlow.VolumeDichotomy.CenteredLimitNormals

/-! # Extracting the actual common potential line on the centered flow chart -/
noncomputable section
open Bundle Set Filter DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)] [SigmaCompactSpace M] [ConnectedSpace M]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

/-- The remaining differential-scalar adapter is explicit here; every other line
hypothesis is constructed from actual canonical fields and smooth convergence. -/
theorem CenteredSmoothFlowChart.exists_centeredPotentialLine_of_ricci_gradient_tendsto
    (hn : normalizedGradientRicciSoliton g f) {x : ℕ → M} {m h r R : ℝ} (hm : 0 < m)
    (hfloor : ∀ n, m ≤ metricScalarAt g (x n)) (hh : 0 < h) (hsmall : h < m / 4)
    (c : CenteredSmoothFlowChart (fun n => scalarBlowupMetric hn (hm.trans_le (hfloor n))) x
      (-h) h (by linarith) r R)
    (hf : Tendsto (fun n => f (x n)) atTop atTop)
    (hq : Tendsto (fun n => metricScalarAt g (x n) / f (x n)) atTop (𝓝 0))
    (hRic : ∀ s ∈ Ioo (-(h / 2)) (h / 2), ∀ y : c.domain.M,
      ∀ w : TangentSpace 𝓘(ℝ, E) y, Tendsto
      (fun n => ricciTensor (c.rowMetric hn n s) y
        (gradFun (c.rowMetric hn n s) (c.rowPotential hn n s) y) w) atTop (𝓝 0)) :
    Nonempty (CenteredPotentialLine hn c) := by
  let p := c.domain.basepoint
  let e := extChartAt 𝓘(ℝ, E) p
  obtain ⟨W, ρ, uLim, hW, hpW, hWt, hρ, hu, hconv, hzero⟩ :=
    c.exists_centered_potential_limit hn hm hfloor hh hf hq
  obtain ⟨F, A, hA, hpA, hAW, hFA⟩ := centeredLimit_exists_scalar_germ p hW hpW hWt hu
  have hcF := centeredLimit_scalar_germ_convergence p hA hAW
    (fun n => c.rowPotential hn (ρ n) 0) uLim F hconv hFA
  let U := e.source ∩ e ⁻¹' A
  have hU : IsOpen U := by
    simpa only [U, e, extChartAt_source_eq_chartAt_source] using
      isOpen_extChartAt_preimage (I := 𝓘(ℝ, E)) p hA
  have hpU : p ∈ U := ⟨mem_extChartAt_source p, hpA⟩
  let V : Cₛ^∞⟮𝓘(ℝ, E); E, TangentSpace 𝓘(ℝ, E) (M := c.domain.M)⟯ :=
    ⟨gradFun (c.flow.family.metric 0) F, gradFun_contMDiff_total _ F.contMDiff⟩
  have hsc {s : ℝ} (hs : s ∈ Ioo (-(h / 2)) (h / 2)) : s ∈ Icc (-h) h :=
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have h0 : (0 : ℝ) ∈ Icc (-h) h := ⟨by linarith, hh.le⟩
  have hgram (s : ℝ) (hs : s ∈ Icc (-h) h) (i j : Fin (Module.finrank ℝ E)) :
      MapCInfConvergenceOnCompacts A
      (fun n => chartGramOnE (c.rowMetric hn (ρ n) s) p i j)
      (chartGramOnE (c.flow.family.metric s) p i j) := by
    intro K hK hKA
    exact (chartGram_mapCInf_of_metricConvergence _ _ c.domain.metric
      ((c.metricConvergence hs).comp_subseq hρ) p i j) K hK (hKA.trans (hAW.trans hWt))
  have hzeroY (y : c.domain.M) (hy : y ∈ U) :
      ∀ᶠ n in atTop, |c.rowPotential hn n 0 y| ≤ 3 := by
    filter_upwards [hzero] with n hrow
    have hz := hrow (e y) (hAW hy.2)
    change |c.rowPotential hn n 0 (e.symm (e y))| ≤ 3 at hz
    rwa [e.left_inv hy.1] at hz
  have hb (y : c.domain.M) (hy : y ∈ U) :=
    c.centered_bounds_on_worldline hn hm hfloor hh hsmall hf hq y (hzeroY y hy)
  have hlength (s : ℝ) (hs : s ∈ Ioo (-(h / 2)) (h / 2)) (y : c.domain.M) (hy : y ∈ U) :=
    (c.centered_gradient_sq_tendsto_one hn hm hfloor hh hsmall hf hq y (hzeroY y hy)
      ⟨hs.1.le,hs.2.le⟩).comp hρ.tendsto_atTop
  have hgrad0 (y : c.domain.M) (hy : y ∈ U) : Tendsto
      (fun n => gradFun (c.rowMetric hn (ρ n) 0) (c.rowPotential hn (ρ n) 0) y)
      atTop (𝓝 (V y)) := centeredLimit_actual_gradient_tendsto _ _ _ F p y
        hA (hAW.trans hWt) hy.1 hy.2 (hgram 0 h0) hcF
  have hFp : ∀ᶠ n in atTop, 0 < f (x (c.seq (ρ n))) :=
    (hf.comp (c.seq_strict.comp hρ).tendsto_atTop).eventually (eventually_gt_atTop 0)
  have hcommon (s : ℝ) (hs : s ∈ Ioo (-(h / 2)) (h / 2)) : ∀ᶠ n in atTop,
      gradFun (c.rowMetric hn (ρ n) 0) (c.rowPotential hn (ρ n) 0) =
        gradFun (c.rowMetric hn (ρ n) s) (c.rowPotential hn (ρ n) s) := by
    filter_upwards [hFp] with n hpos
    funext y
    exact localSign_pullback_centered_gradient_time_eq hn
      (hm.trans_le (hfloor (c.seq (ρ n)))) (hm.trans_le (hfloor (c.seq (ρ n))))
      (by linarith [hs.2,hfloor (c.seq (ρ n))]) hpos
      (c.chartMap (ρ n)) (c.localDiffeo (ρ n)) y
  have hgrad (s : ℝ) (hs : s ∈ Ioo (-(h / 2)) (h / 2)) (y : c.domain.M) (hy : y ∈ U) :
      Tendsto (fun n => gradFun (c.rowMetric hn (ρ n) s) (c.rowPotential hn (ρ n) s) y)
        atTop (𝓝 (V y)) := (hgrad0 y hy).congr'
          ((hcommon s hs).mono fun n hn => congrFun hn y)
  have hparallel (s : ℝ) (hs : s ∈ Ioo (-(h / 2)) (h / 2)) (y : c.domain.M) (hy : y ∈ U)
      (v : TangentSpace 𝓘(ℝ, E) y) : (LeviCivita (c.flow.family.metric s)) V y v = 0 := by
    apply centeredLimit_extracted_gradient_parallel
      (fun n => c.rowMetric hn (ρ n) 0) (fun n => c.rowMetric hn (ρ n) s)
      (c.flow.family.metric 0) (c.flow.family.metric s)
      (fun n => c.rowPotential hn (ρ n) 0) F p y hA (hAW.trans hWt) hy.1 hy.2
      (hgram 0 h0) hcF
    · intro i j k
      exact tendsto_of_cInf (mapCInfConvergence_chartChristoffel_of_gram _ _ p hA
        (hAW.trans hWt) (hgram s (hsc hs)) i j k) hy.2
    · intro i j
      have ht := tendsto_of_cInf (hgram s (hsc hs) i j) hy.2
      change Tendsto (fun n => chartGramMatrix (c.rowMetric hn (ρ n) s) p
        (e.symm (e y)) i j) atTop
        (𝓝 (chartGramMatrix (c.flow.family.metric s) p (e.symm (e y)) i j)) at ht
      rwa [e.left_inv hy.1] at ht
    · intro v w
      have ht := (c.centered_hessian_tendsto_zero hn hm hfloor hh hsmall hf hq
        ⟨hs.1.le,hs.2.le⟩ y v w).comp hρ.tendsto_atTop
      apply ht.congr'
      filter_upwards [hcommon s hs] with n heq
      rw [heq]
      exact hessFun_eq_cov_grad _ (c.rowPotential hn (ρ n) s).contMDiff y v w
  have hRicV (s : ℝ) (hs : s ∈ Ioo (-(h / 2)) (h / 2)) (y : c.domain.M) (hy : y ∈ U)
      (w : TangentSpace 𝓘(ℝ, E) y) : ricciTensor (c.flow.family.metric s) y (V y) w = 0 :=
    tendsto_nhds_unique
      (centeredLimit_ricci_tendsto _ _ c.domain.metric
        ((c.metricConvergence (hsc hs)).comp_subseq hρ) y _ (fun _ => w) (V y) w
        (hgrad s hs y hy) tendsto_const_nhds)
      ((hRic s hs y w).comp hρ.tendsto_atTop)
  refine ⟨{
    seq := ρ
    strict := hρ
    a := h / 2
    a_pos := by linarith
    le_chart := by linarith
    U := U
    open_U := hU
    center := hpU
    V := V
    unit := ?_
    parallel := hparallel
    dual := ?_
    bounded := ?_
    normal := ?_ }⟩
  · intro y hy
    have hs0 : (0 : ℝ) ∈ Ioo (-(h / 2)) (h / 2) := ⟨by linarith, by linarith⟩
    exact tendsto_nhds_unique
      (centeredLimit_inner_tendsto _ _ c.domain.metric
        ((c.metricConvergence h0).comp_subseq hρ) y _ _ (V y) (V y)
        (hgrad0 y hy) (hgrad0 y hy)) (hlength 0 hs0 y hy)
  · intro s hs y hy w
    exact centeredLimit_flow_dual_eq_of_Ricci_zero c.flow c.solution isOpen_Ioo
      (convex_Ioo _ _).isPreconnected (fun t ht => by
        change t ∈ Ioo (-h) h
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩) V hRicV hs
      ⟨by linarith,by linarith⟩ hy w
  · intro s hs y hy
    exact ⟨3 + h / 2, hρ.tendsto_atTop.eventually
      ((hb y hy).mono fun n hn => hn s ⟨hs.1.le,hs.2.le⟩)⟩
  · intro s hs y hy
    exact (centeredLimit_potentialUnitNormal_tendsto _ _ y (V y)
      (hgrad s hs y hy) (hlength s hs y hy)).1

end RicciFlow.VolumeDichotomy
