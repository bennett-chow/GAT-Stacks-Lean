/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.HLimGenShiStatements
import RicciFlow.Bamler.Structure.HLimGenForwardWindowCompactness
import RicciFlow.Bamler.Structure.RowSliceGenChartBallsKids
import RicciFlow.Analysis.Heat.ChartCurvDerivJetBoundClosed

/-! # hLim general-`n` port, row 22: the past curvature derivative bound in dimension `n`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, TeX line 7147.
Plan `the project notes`, §2 row 22.

`centredPastCurvDerivBoundGen_of_jet` is the proof of `centredPastCurvDerivBound_of_jet`
(`CentredForwardShiLeavesProof.lean`) with the model `ℝⁿ`. The jet child
`ChartCurvDerivJetBoundStatement` is already stated in every dimension `d`; it is applied at
`d = n`. The positive lower bound of the limit coefficients on unit vectors is
`exists_pullback_coeff_lower_gen` (`RowSliceGenChartBallsKids.lean`, needs `0 < n`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

open DifferentialGeometry.Geometry RicciFlow.Analysis.Heat.HamiltonChart in
/-- **The past curvature derivative bound on one coordinate ball, in dimension `n`** (proof
of `centredPastCurvDerivBound_chart`), from the jet child: on
`B̄(z₀, r)` with `B̄(z₀, 2r) ⊆ c.target`, the past `C^{m+2}` convergence gives eventually
uniform ellipticity and `C^{m+2}` bounds of the pulled back coefficients at the times
`sᵢ + t`, `t ∈ [-min η (1/2), 0]`. -/
theorem centredPastCurvDerivBoundGen_chart {n : ℕ} (hJ : ChartCurvDerivJetBoundStatement.{u} E)
    (hdim : Module.finrank ℝ E = n) (hn : 0 < n) (X : ℕ → ClosedUnitRicciSource.{u} E) (s : ℕ → ℝ)
    {Limit : Type u} [TopologicalSpace Limit] [ChartedSpace (EuclideanSpace ℝ (Fin n)) Limit]
    [IsManifold (𝓡 n) ∞ Limit] (metric : SmoothRiemannianMetric (𝓡 n) Limit)
    (domain : ℕ → Set Limit) (chart : ∀ i, Limit → (X i).data.M)
    (hreg : ∀ i, Icc (s i - 1) (s i + 1) ⊆ (X i).domain.regular)
    (hexh : ∀ K : Set Limit, IsCompact K → ∀ᶠ i in atTop, K ⊆ domain i)
    (hsm : ∀ i, ContMDiffOn (𝓡 n) 𝓘(ℝ, E) ∞ (chart i) (domain i))
    {c : OpenPartialHomeomorph Limit (EuclideanSpace ℝ (Fin n))}
    (hc : c ∈ atlas (EuclideanSpace ℝ (Fin n)) Limit) {z₀ : EuclideanSpace ℝ (Fin n)} {r : ℝ}
    (hr : 0 < r) (hball : Metric.closedBall z₀ (2 * r) ⊆ c.target) {η : ℝ} (m : ℕ)
    (hconv : MapCPConvergenceOn (Icc (-η) 0 ×ˢ (Metric.closedBall z₀ r ×ˢ
        (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1))) (m + 2)
      (fun i => rowMetricCoord (X i).data.S.base.metric (s i) (chart i) c)
      (limitMetricCoord metric c)) :
    ∃ C : ℝ, ∀ᶠ i in atTop, ∀ z ∈ Metric.closedBall z₀ r, ∀ t ∈ Icc (-min η (1 / 2)) 0,
      curvDerivNorm m ((X i).data.S.base.metric (s i + t)) (chart i (c.symm z)) ≤ C := by
  have hcs : ContMDiffOn (𝓡 n) (𝓡 n) ∞ c.symm c.target :=
    contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc)
  have hr2 : Metric.closedBall z₀ r ⊆ Metric.closedBall z₀ (2 * r) :=
    Metric.closedBall_subset_closedBall (by linarith)
  -- the limit coefficients
  set Ginf : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      ℝ := fun q => pullbackMetricCoefficients metric c.symm q.1 q.2.1 q.2.2
  have hB₀ : ContDiffOn ℝ ∞ (pullbackMetricCoefficients metric c.symm) c.target :=
    contDiffOn_pullback_metric_coefficients _ c.open_target hcs
  have hG : ContDiffOn ℝ ∞ Ginf (c.target ×ˢ univ) := by
    have h1 := (hB₀.comp contDiffOn_fst fun q hq => hq.1).clm_apply
      ((contDiff_fst.comp contDiff_snd).contDiffOn (s := c.target ×ˢ
        (univ : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))))
    exact h1.clm_apply ((contDiff_snd.comp contDiff_snd).contDiffOn (s := c.target ×ˢ
      (univ : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))))
  -- bounds of the derivatives of the limit on the compact set
  set O : Set (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin n)) := univ ×ˢ (c.target ×ˢ univ)
  have hO : IsOpen O := isOpen_univ.prod (c.open_target.prod isOpen_univ)
  have hLsm : ContDiffOn ℝ ∞ (limitMetricCoord metric c) O :=
    hG.comp contDiffOn_snd fun q hq => hq.2
  set Q : Set (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin n)) := Icc (-η) 0 ×ˢ (Metric.closedBall z₀ r ×ˢ
        (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1))
  have hQc : IsCompact Q := isCompact_Icc.prod ((isCompact_closedBall _ _).prod
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)))
  have hQO : Q ⊆ O := fun q hq => ⟨mem_univ _, hball (hr2 hq.2.1), mem_univ _⟩
  have hLb : ∀ j : ℕ, ∃ D : ℝ, ∀ q ∈ Q,
      ‖iteratedFDeriv ℝ j (limitMetricCoord metric c) q‖ ≤ D := by
    intro j
    have hcont : ContinuousOn (iteratedFDeriv ℝ j (limitMetricCoord metric c)) O :=
      (hLsm.continuousOn_iteratedFDerivWithin (natCast_le_infty j) hO.uniqueDiffOn).congr
        fun x hx => (iteratedFDerivWithin_of_isOpen j hO hx).symm
    exact hQc.exists_bound_of_continuousOn (hcont.mono hQO)
  choose D hD using hLb
  obtain ⟨Dm, hDm0, hDm⟩ := exists_nonneg_bound_le (m + 2) D
  -- the minimum of the limit on unit vectors
  obtain ⟨μ, hμ, hμle⟩ : ∃ μ : ℝ, 0 < μ ∧ ∀ z ∈ Metric.closedBall z₀ r,
      ∀ v : EuclideanSpace ℝ (Fin n), ‖v‖ = 1 → μ ≤ Ginf (z, v, v) :=
    exists_pullback_coeff_lower_gen metric hc hr.le (hr2.trans hball) hn
  -- the jet child
  obtain ⟨C, hC⟩ := hJ n m (μ / 2) (1 + Dm) (half_pos hμ)
  obtain ⟨k0, hk0⟩ := hconv (min (μ / 2) 1) (lt_min (half_pos hμ) one_pos)
  have hLc : IsCompact (c.symm '' Metric.closedBall z₀ (2 * r)) :=
    (isCompact_closedBall _ _).image_of_continuousOn (hcs.continuousOn.mono hball)
  refine ⟨C, ?_⟩
  filter_upwards [eventually_ge_atTop k0, hexh _ hLc] with i hik hiL z hz t ht
  have hη' : -η ≤ t := le_trans (neg_le_neg (min_le_left _ _)) ht.1
  have ht1 : t ∈ Ioo (-1 : ℝ) 1 :=
    ⟨by linarith [ht.1, min_le_right η (1 / 2)], by linarith [ht.2]⟩
  set U := Metric.ball z₀ (2 * r)
  have hΦU : ContMDiffOn (𝓡 n) 𝓘(ℝ, E) ∞ (chart i ∘ c.symm) U :=
    (hsm i).comp (hcs.mono (Metric.ball_subset_closedBall.trans hball))
      fun y hy => hiL ⟨y, Metric.ball_subset_closedBall hy, rfl⟩
  have hzU : z ∈ U := Metric.mem_ball.2 (lt_of_le_of_lt (Metric.mem_closedBall.1 hz)
    (by linarith))
  have hRsm : ∀ y : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin n), y.1 ∈ Ioo (-1 : ℝ) 1 → y.2.1 ∈ U →
      ContDiffAt ℝ ∞ (rowMetricCoord (X i).data.S.base.metric (s i) (chart i) c) y :=
    fun y hy1 hy2 => (X i).rowMetricCoord_contDiffAt_hlimGen (hreg i) (chart i) c hy1
      ((hΦU _ hy2).contMDiffAt (Metric.isOpen_ball.mem_nhds hy2))
  -- the pulled back coefficients at time `sᵢ + t`
  set H := pullbackMetricCoefficients ((X i).data.S.base.metric (s i + t))
    (chart i ∘ c.symm)
  have hRH : ∀ y v w : EuclideanSpace ℝ (Fin n),
      rowMetricCoord (X i).data.S.base.metric (s i) (chart i) c (t, y, v, w) = H y v w :=
    fun _ _ _ => rfl
  -- ellipticity
  have hlow : ∀ v, μ / 2 * ‖v‖ ^ 2 ≤ H z v v := by
    have hunit : ∀ u : EuclideanSpace ℝ (Fin n), ‖u‖ = 1 → μ / 2 ≤ H z u u := by
      intro u hu
      have hmem : (t, z, u, u) ∈ Q := ⟨⟨hη', ht.2⟩, hz, by simp [hu], by simp [hu]⟩
      have h0 := hk0 i hik 0 (Nat.zero_le _) (t, z, u, u) hmem
      simp only [mapDerivNorm, norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h0
      have h4 := abs_le.mp (h0.trans (min_le_left _ _))
      rw [hRH] at h4
      have h2 : Ginf (z, u, u) = limitMetricCoord metric c (t, z, u, u) := rfl
      have h3 := hμle z hz u hu
      linarith [h4.1]
    intro v
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
    have hu : ‖‖v‖⁻¹ • v‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
    have hvu : ‖v‖ • (‖v‖⁻¹ • v) = v := by rw [smul_smul, mul_inv_cancel₀ hn, one_smul]
    have hexp : H z v v = ‖v‖ ^ 2 * H z (‖v‖⁻¹ • v) (‖v‖⁻¹ • v) := by
      conv_lhs => rw [← hvu]
      simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hexp]
    have := hunit _ hu
    nlinarith [sq_nonneg ‖v‖]
  -- jets
  have hHz : ContDiffAt ℝ ∞ H z :=
    (contDiffOn_pullback_metric_coefficients _ Metric.isOpen_ball hΦU).contDiffAt
      (Metric.isOpen_ball.mem_nhds hzU)
  have hjets : ∀ j ≤ m + 2, ‖iteratedFDeriv ℝ j H z‖ ≤ 1 + Dm := by
    intro j hj
    refine norm_iteratedFDeriv_bilin_le hHz j (by linarith) fun v w hv hw => ?_
    let Λ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin n) ×
        EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) :=
      (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).prod
        ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).prod 0)
    have hΛ : ‖Λ‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => by simp [Λ, Prod.norm_def]
    let a : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
        EuclideanSpace ℝ (Fin n) := (t, 0, v, w)
    have hΛa (y : EuclideanSpace ℝ (Fin n)) : Λ y + a = (t, y, v, w) := by simp [Λ, a]
    set R := rowMetricCoord (X i).data.S.base.metric (s i) (chart i) c
    have hS : IsOpen ((fun p => p + a) ⁻¹' (Ioo (-1 : ℝ) 1 ×ˢ (U ×ˢ
        (univ : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))))) :=
      (isOpen_Ioo.prod (Metric.isOpen_ball.prod isOpen_univ)).preimage
        (continuous_id.add continuous_const)
    have hRS : ContDiffOn ℝ ∞ (fun p => R (p + a)) ((fun p => p + a) ⁻¹' (Ioo (-1 : ℝ) 1 ×ˢ
        (U ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))))) := by
      intro p hp
      exact ((hRsm _ hp.1 hp.2.1).comp p
        (contDiff_id.add contDiff_const).contDiffAt).contDiffWithinAt
    have hzS : Λ z ∈ (fun p => p + a) ⁻¹' (Ioo (-1 : ℝ) 1 ×ˢ
        (U ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))))) := by
      rw [Set.mem_preimage, hΛa]
      exact ⟨ht1, hzU, mem_univ _⟩
    have hcomp := chartMetric_norm_iteratedFDeriv_comp_clm_le hS hRS Λ hzS j
    have hfun : (fun y => H y v w) = (fun p => R (p + a)) ∘ Λ := by
      funext y
      simp only [Function.comp_apply, hΛa]
      rfl
    rw [hfun]
    refine hcomp.trans ?_
    rw [iteratedFDeriv_comp_add_right, hΛa]
    have hmem : (t, z, v, w) ∈ Q :=
      ⟨⟨hη', ht.2⟩, hz, by simp [hv], by simp [hw]⟩
    have hRt : ContDiffAt ℝ ∞ R (t, z, v, w) := hRsm _ ht1 hzU
    have hLt : ContDiffAt ℝ ∞ (limitMetricCoord metric c) (t, z, v, w) :=
      hLsm.contDiffAt (hO.mem_nhds (hQO hmem))
    have hsplit : R = (fun y => R y - limitMetricCoord metric c y) +
        limitMetricCoord metric c := by
      funext y
      simp
    have hdiff := hk0 i hik j hj (t, z, v, w) hmem
    simp only [mapDerivNorm] at hdiff
    have hb : ‖iteratedFDeriv ℝ j R (t, z, v, w)‖ ≤ 1 + Dm := by
      rw [hsplit, iteratedFDeriv_add_apply ((hRt.sub hLt).of_le (natCast_le_infty j))
        (hLt.of_le (natCast_le_infty j))]
      exact (norm_add_le _ _).trans (add_le_add (hdiff.trans (min_le_right _ _))
        ((hD j _ hmem).trans (hDm j hj)))
    have hpow : ‖Λ‖ ^ j ≤ 1 := pow_le_one₀ (norm_nonneg _) hΛ
    calc _ ≤ (1 + Dm) * 1 := mul_le_mul hb hpow (by positivity) (by linarith)
      _ = 1 + Dm := mul_one _
  exact hC (X i).data.M ((X i).data.S.base.metric (s i + t)) (chart i ∘ c.symm) U z
    hdim.symm Metric.isOpen_ball hΦU hzU hlow hjets

open RicciFlow.Analysis.Heat.HamiltonChart in
/-- **The past curvature derivative bound in dimension `n`, from the jet child** (proof of
`centredPastCurvDerivBound_of_jet`). Cover `K` by finitely many
coordinate balls `B(z_x, r_x)` of atlas charts with `B̄(z_x, 2 r_x) ⊆ target`, apply
`centredPastCurvDerivBoundGen_chart` on each, and take the minimum window and the maximum
constant. -/
theorem centredPastCurvDerivBoundGen_of_jet {n : ℕ}
    (hJ : ChartCurvDerivJetBoundStatement.{u} E) :
    CentredPastCurvDerivBoundStatementGen.{u} E n := by
  classical
  intro hdim hn X s Limit _ _ _ _ _ metric domain chart hreg _ hexh hsm hpast K hK
  have hloc : ∀ x : Limit, ∃ c ∈ atlas (EuclideanSpace ℝ (Fin n)) Limit,
      ∃ r : ℝ, 0 < r ∧ x ∈ c.source ∧ Metric.closedBall (c x) (2 * r) ⊆ c.target := by
    intro x
    refine ⟨chartAt _ x, chart_mem_atlas _ x, ?_⟩
    have hmem := (chartAt (EuclideanSpace ℝ (Fin n)) x).map_source (mem_chart_source _ x)
    obtain ⟨ε, hε, hεt⟩ := Metric.isOpen_iff.mp (chartAt _ x).open_target _ hmem
    exact ⟨ε / 4, by positivity, mem_chart_source _ x,
      (Metric.closedBall_subset_ball (by linarith)).trans hεt⟩
  choose cx hcx rx hrx hxs hxt using hloc
  let O : Limit → Set Limit := fun x => (cx x).source ∩ (cx x) ⁻¹' Metric.ball (cx x x) (rx x)
  have hOo : ∀ x, IsOpen (O x) := fun x => (cx x).isOpen_inter_preimage Metric.isOpen_ball
  have hxO : ∀ x, x ∈ O x := fun x => ⟨hxs x, Metric.mem_ball_self (hrx x)⟩
  obtain ⟨t, htK⟩ := hK.elim_finite_subcover O hOo
    (fun x _ => mem_iUnion.2 ⟨x, hxO x⟩)
  have hball : ∀ x, Metric.closedBall (cx x x) (rx x) ⊆ (cx x).target := fun x =>
    (Metric.closedBall_subset_closedBall (by linarith [hrx x])).trans (hxt x)
  choose ηx hηx hconvx using fun x => hpast (cx x) (hcx x) _ (hball x)
    (isCompact_closedBall _ _)
  have hηmin : ∀ t : Finset Limit, ∃ η : ℝ, 0 < η ∧ ∀ x ∈ t, η ≤ min (ηx x) (1 / 2) := by
    intro t
    induction t using Finset.induction_on with
    | empty => exact ⟨1, one_pos, by simp⟩
    | insert a t _ ih =>
      obtain ⟨η, h1, h2⟩ := ih
      refine ⟨min η (min (ηx a) (1 / 2)), lt_min h1 (lt_min (hηx a) (by norm_num)), ?_⟩
      intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (h2 x hx)
  obtain ⟨η, hη, hηle⟩ := hηmin t
  refine ⟨η, hη, fun m => ?_⟩
  have hcomb : ∀ t : Finset Limit, ∃ C : ℝ, ∀ᶠ i in atTop, ∀ x ∈ t,
      ∀ z ∈ Metric.closedBall (cx x x) (rx x), ∀ τ ∈ Icc (-min (ηx x) (1 / 2)) 0,
        curvDerivNorm m ((X i).data.S.base.metric (s i + τ)) (chart i ((cx x).symm z)) ≤
          C := by
    intro t
    induction t using Finset.induction_on with
    | empty => exact ⟨0, Eventually.of_forall fun _ x hx => absurd hx (by simp)⟩
    | insert a t _ ih =>
      obtain ⟨C, hC⟩ := ih
      obtain ⟨Ca, hCa⟩ := centredPastCurvDerivBoundGen_chart hJ hdim (by omega) X s metric
        domain chart hreg hexh hsm (hcx a) (hrx a) (hxt a) m (hconvx a (m + 2))
      refine ⟨max C Ca, (hC.and hCa).mono fun i hi x hx z hz τ hτ => ?_⟩
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact (hi.2 z hz τ hτ).trans (le_max_right _ _)
      · exact (hi.1 x hx z hz τ hτ).trans (le_max_left _ _)
  obtain ⟨C, hC⟩ := hcomb t
  refine ⟨C, hC.mono fun i hi y hy τ hτ => ?_⟩
  obtain ⟨x, hxt', hyx⟩ := Set.mem_iUnion₂.1 (htK hy)
  have hz : cx x y ∈ Metric.closedBall (cx x x) (rx x) :=
    Metric.ball_subset_closedBall hyx.2
  have h := hi x hxt' (cx x y) hz τ ⟨(neg_le_neg (hηle x hxt')).trans hτ.1, hτ.2⟩
  rw [(cx x).left_inv hyx.1] at h
  rw [nablaKRm04NormSqIntrinsic_eq_curvDerivNormSq]
  exact h

/-- The n=4 past curvature derivative bound from the Gen one at `n = 4`. -/
theorem centredPastCurvDerivBound_of_gen_four : CentredPastCurvDerivBoundStatement.{u} E :=
  centredPastCurvDerivBoundStatementGen_four.1
    (centredPastCurvDerivBoundGen_of_jet
      (RicciFlow.Analysis.Heat.HamiltonChart.chartCurvDerivJetBound E))

end RicciFlow.Bamler.Structure
