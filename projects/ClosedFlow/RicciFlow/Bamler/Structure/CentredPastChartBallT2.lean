/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredShiChildrenProof
import RicciFlow.Geometry.ChartBallCaptureProof

/-! # The past ball capture of the centred Shi bound, over the Hausdorff capture

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, TeX line 7147; the child
`CentredPastChartBallStatement` of `CentredForwardShiLeavesProof.lean`.

`centredPastChartBall_of_capture'` repeats `centredPastChartBall_of_capture`
(`CentredShiChildrenProof.lean`) over `RicciFlow.Geometry.ChartBallCaptureStatement'`, the
capture statement with `[T2Space M]` (the unprimed one is false without it; see
`ChartBallCaptureProof.lean`). The row manifolds are Hausdorff by the local instance
`PointedFlowData.t2`. `centredPastChartBall` closes it with `chartBallCapture'`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The past ball capture** (`CentredPastChartBallStatement`), over the Hausdorff capture
statement `RicciFlow.Geometry.ChartBallCaptureStatement'`. The proof is that of
`centredPastChartBall_of_capture`. -/
theorem centredPastChartBall_of_capture'
    (hcap : RicciFlow.Geometry.ChartBallCaptureStatement'.{u} E) :
    CentredPastChartBallStatement.{u} E := by
  classical
  intro hdim X s Limit _ _ _ _ _ metric domain chart hreg _ hexh hsm hpast K hK
  -- local coordinate balls
  have hloc : ∀ x : Limit, ∃ c ∈ atlas (EuclideanSpace ℝ (Fin 4)) Limit,
      ∃ r : ℝ, 0 < r ∧ x ∈ c.source ∧ Metric.closedBall (c x) (4 * r) ⊆ c.target := by
    intro x
    refine ⟨chartAt _ x, chart_mem_atlas _ x, ?_⟩
    have hmem := (chartAt (EuclideanSpace ℝ (Fin 4)) x).map_source (mem_chart_source _ x)
    obtain ⟨ε, hε, hεt⟩ := Metric.isOpen_iff.mp (chartAt _ x).open_target _ hmem
    exact ⟨ε / 8, by positivity, mem_chart_source _ x,
      (Metric.closedBall_subset_ball (by linarith)).trans hεt⟩
  choose cx hcx rx hrx hxs hxt using hloc
  have hcs : ∀ x, ContMDiffOn (𝓡 4) (𝓡 4) ∞ (cx x).symm (cx x).target := fun x =>
    contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (hcx x))
  have hsub : ∀ x {a : ℝ}, a ≤ 4 * rx x →
      Metric.closedBall (cx x x) a ⊆ (cx x).target := fun x a ha =>
    (Metric.closedBall_subset_closedBall ha).trans (hxt x)
  let O : Limit → Set Limit := fun x => (cx x).source ∩ (cx x) ⁻¹' Metric.ball (cx x x) (rx x)
  have hOo : ∀ x, IsOpen (O x) := fun x => (cx x).isOpen_inter_preimage Metric.isOpen_ball
  have hxO : ∀ x, x ∈ O x := fun x => ⟨hxs x, Metric.mem_ball_self (hrx x)⟩
  obtain ⟨t, htK⟩ := hK.elim_finite_subcover O hOo (fun x _ => mem_iUnion.2 ⟨x, hxO x⟩)
  -- the compact set `K''`
  have hcomp : ∀ x {a : ℝ}, a ≤ 4 * rx x →
      IsCompact ((cx x).symm '' Metric.closedBall (cx x x) a) := fun x a ha =>
    (isCompact_closedBall _ _).image_of_continuousOn ((hcs x).continuousOn.mono (hsub x ha))
  set K'' : Set Limit := ⋃ x ∈ t, (cx x).symm '' Metric.closedBall (cx x x) (2 * rx x)
  have hK'' : IsCompact K'' :=
    t.isCompact_biUnion fun x _ => hcomp x (by linarith [hrx x])
  -- the past windows and the lower bounds of the limit
  choose ηx hηx hconvx using fun x => hpast (cx x) (hcx x) _
    (hsub x (a := 2 * rx x) (by linarith [hrx x])) (isCompact_closedBall _ _)
  choose μx hμx hμle using fun x => exists_pullback_coeff_lower metric (hcx x)
    (R := 2 * rx x) (by linarith [hrx x]) (hsub x (by linarith [hrx x]))
  obtain ⟨η₀, hη₀, hη₀le⟩ := exists_pos_le_of_finset t ηx fun x _ => hηx x
  refine ⟨K'', hK'', η₀, hη₀, fun η hη => ?_⟩
  obtain ⟨ρ, hρ, hρle⟩ := exists_pos_le_of_finset t
    (fun x => Real.sqrt (μx x / 2) * rx x / 2) fun x _ => by
      have := Real.sqrt_pos.2 (half_pos (hμx x))
      have := hrx x
      positivity
  refine ⟨ρ, hρ, ?_⟩
  -- the eventual properties, one chart at a time
  have hev : ∀ x ∈ t, ∀ᶠ i in atTop,
      (cx x).symm '' Metric.closedBall (cx x x) (3 * rx x) ⊆ domain i ∧
      ∀ y ∈ Metric.closedBall (cx x x) (2 * rx x), ∀ v, μx x / 2 * ‖v‖ ^ 2 ≤
        pullbackMetricCoefficients ((X i).data.S.base.metric (s i - η))
          (chart i ∘ (cx x).symm) y v v := by
    intro x hx
    obtain ⟨k0, hk0⟩ := hconvx x 0 (μx x / 2) (half_pos (hμx x))
    filter_upwards [hexh _ (hcomp x (a := 3 * rx x) (by linarith [hrx x])),
      eventually_ge_atTop k0]
      with i hiD hik
    refine ⟨hiD, fun y hy => le_bilin_of_unit _ fun u hu => ?_⟩
    have hmem : ((-η, y, u, u) : ℝ × EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ×
        EuclideanSpace ℝ (Fin 4)) ∈ Icc (-ηx x) 0 ×ˢ (Metric.closedBall (cx x x) (2 * rx x) ×ˢ
          (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1)) :=
      ⟨⟨neg_le_neg ((hη.2).trans (hη₀le x hx)), by linarith [hη.1]⟩, hy,
        by simp [hu], by simp [hu]⟩
    have h0 := hk0 i hik 0 le_rfl _ hmem
    simp only [mapDerivNorm, norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h0
    have h4 := (abs_le.mp h0).1
    have hR : rowMetricCoord (X i).data.S.base.metric (s i) (chart i) (cx x) (-η, y, u, u) =
        pullbackMetricCoefficients ((X i).data.S.base.metric (s i - η))
          (chart i ∘ (cx x).symm) y u u := by
      rw [sub_eq_add_neg]
      rfl
    have hL : limitMetricCoord metric (cx x) (-η, y, u, u) =
        pullbackMetricCoefficients metric (cx x).symm y u u := rfl
    rw [hR, hL] at h4
    have h3 := hμle x y hy u hu
    linarith
  filter_upwards [(Filter.eventually_all_finset t).2 hev] with i hi
  intro x' hx' p hp
  obtain ⟨x, hxt', hx'O⟩ := Set.mem_iUnion₂.1 (htK hx')
  obtain ⟨hiD, hiL⟩ := hi x hxt'
  set z := cx x x' with hz
  have hzb : dist z (cx x x) < rx x := hx'O.2
  have hΦ : ContMDiffOn (𝓡 4) 𝓘(ℝ, E) ∞ (chart i ∘ (cx x).symm)
      (Metric.ball (cx x x) (3 * rx x)) :=
    (hsm i).comp ((hcs x).mono (Metric.ball_subset_closedBall.trans
      (hsub x (by linarith [hrx x])))) fun y hy =>
        hiD ⟨y, Metric.ball_subset_closedBall hy, rfl⟩
  have hball3 : Metric.closedBall z (rx x) ⊆ Metric.ball (cx x x) (3 * rx x) := by
    intro y hy
    rw [Metric.mem_ball]
    linarith [dist_triangle y z (cx x x), Metric.mem_closedBall.1 hy, hrx x]
  have hball2 : Metric.closedBall z (rx x) ⊆ Metric.closedBall (cx x x) (2 * rx x) := by
    intro y hy
    rw [Metric.mem_closedBall]
    linarith [dist_triangle y z (cx x x), Metric.mem_closedBall.1 hy]
  have hzx : (chart i ∘ (cx x).symm) z = chart i x' := by
    simp only [Function.comp_apply, hz, (cx x).left_inv hx'O.1]
  have hlt : riemannianEDistOf (I := 𝓘(ℝ, E)) ((X i).data.S.base.metric (s i - η))
      ((chart i ∘ (cx x).symm) z) p < ENNReal.ofReal (Real.sqrt (μx x / 2) * rx x) := by
    rw [hzx]
    refine hp.trans_lt ((ENNReal.ofReal_lt_ofReal_iff ?_).2 ?_)
    · have := Real.sqrt_pos.2 (half_pos (hμx x))
      have := hrx x
      positivity
    · have h1 := hρle x hxt'
      have : 0 < Real.sqrt (μx x / 2) * rx x := by
        have := Real.sqrt_pos.2 (half_pos (hμx x))
        have := hrx x
        positivity
      linarith
  obtain ⟨y, hy, hyp⟩ := hcap 4 (X i).data.M ((X i).data.S.base.metric (s i - η))
    (chart i ∘ (cx x).symm) (Metric.ball (cx x x) (3 * rx x)) z (rx x) (μx x / 2)
    hdim.symm Metric.isOpen_ball hΦ (half_pos (hμx x)) hball3
    (fun y hy => hiL y (hball2 hy)) p hlt
  exact ⟨(cx x).symm y, Set.mem_biUnion hxt' ⟨y, hball2 hy, rfl⟩, hyp⟩

/-- **The past ball capture** (`CentredPastChartBallStatement`), proved: the Hausdorff capture
`RicciFlow.Geometry.chartBallCapture'` closes `centredPastChartBall_of_capture'`. -/
theorem centredPastChartBall : CentredPastChartBallStatement.{u} E :=
  centredPastChartBall_of_capture' (RicciFlow.Geometry.chartBallCapture'.{u} E)

end RicciFlow.Bamler.Structure
