/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredForwardShiLeavesProof
import RicciFlow.Geometry.ChartBallCapture

/-! # The past ball capture of the centred Shi bound

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, TeX line 7147; the child
`CentredPastChartBallStatement` of `CentredForwardShiLeavesProof.lean`.

Proved here: `centredPastChartBall_of_capture`, the statement over the generic Riemannian
child `RicciFlow.Geometry.ChartBallCaptureStatement` (path lifting through an immersed
coordinate ball with a metric lower bound). Cover `K` by finitely many coordinate balls
`B(z_x, r_x)` of atlas charts `c_x` with `B̄(z_x, 4 r_x) ⊆ c_x.target`; put
`K'' = ⋃ c_x.symm B̄(z_x, 2 r_x)` and let `η₀` be the minimum of the past convergence windows
of the `B̄(z_x, 2 r_x)`. The limit coefficients are `≥ μ_x` on `B̄(z_x, 2 r_x)`; by the past
`C⁰` convergence at `σ = -η`, eventually `(chart i ∘ c_x.symm)^* g_i(sᵢ - η) ≥ μ_x / 2` there,
and the capture child on `B̄(c_x y, r_x)` applies with `ρ ≤ √(μ_x / 2) r_x / 2`.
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

/-- A positive lower bound of finitely many positive numbers. -/
theorem exists_pos_le_of_finset {α : Type*} (t : Finset α) (f : α → ℝ)
    (hf : ∀ x ∈ t, 0 < f x) : ∃ η : ℝ, 0 < η ∧ ∀ x ∈ t, η ≤ f x := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert a t _ ih =>
    obtain ⟨η, h1, h2⟩ := ih fun x hx => hf x (Finset.mem_insert_of_mem hx)
    refine ⟨min η (f a), lt_min h1 (hf a (Finset.mem_insert_self a t)), ?_⟩
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (h2 x hx)

/-- The coordinate coefficients of a metric in an atlas chart have a positive lower bound on
unit vectors over a closed ball inside the chart target. -/
theorem exists_pullback_coeff_lower {Limit : Type*} [TopologicalSpace Limit]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) Limit] [IsManifold (𝓡 4) ∞ Limit]
    (metric : SmoothRiemannianMetric (𝓡 4) Limit)
    {c : OpenPartialHomeomorph Limit (EuclideanSpace ℝ (Fin 4))}
    (hc : c ∈ atlas (EuclideanSpace ℝ (Fin 4)) Limit) {z₀ : EuclideanSpace ℝ (Fin 4)} {R : ℝ}
    (hR : 0 ≤ R) (hball : Metric.closedBall z₀ R ⊆ c.target) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ z ∈ Metric.closedBall z₀ R, ∀ v : EuclideanSpace ℝ (Fin 4),
      ‖v‖ = 1 → μ ≤ pullbackMetricCoefficients metric c.symm z v v := by
  have hcs : ContMDiffOn (𝓡 4) (𝓡 4) ∞ c.symm c.target :=
    contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc)
  set Ginf : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) →
      ℝ := fun q => pullbackMetricCoefficients metric c.symm q.1 q.2.1 q.2.2
  have hB₀ : ContDiffOn ℝ ∞ (pullbackMetricCoefficients metric c.symm) c.target :=
    contDiffOn_pullback_metric_coefficients _ c.open_target hcs
  have hG : ContDiffOn ℝ ∞ Ginf (c.target ×ˢ univ) := by
    have h1 := (hB₀.comp contDiffOn_fst fun q hq => hq.1).clm_apply
      ((contDiff_fst.comp contDiff_snd).contDiffOn (s := c.target ×ˢ
        (univ : Set (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)))))
    exact h1.clm_apply ((contDiff_snd.comp contDiff_snd).contDiffOn (s := c.target ×ˢ
      (univ : Set (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)))))
  have hmd : c.MDifferentiable (𝓡 4) (𝓡 4) := mdifferentiable_of_mem_atlas hc
  have hGpos : ∀ z ∈ c.target, ∀ v, v ≠ 0 → 0 < Ginf (z, v, v) := by
    intro z hz v hv
    have hbij := hmd.symm.mfderiv_bijective (x := z) (by rwa [c.symm_source])
    exact pullbackMetricCoefficients_pos metric hbij.1 hv
  have hPc : IsCompact (Metric.closedBall z₀ R ×ˢ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    (isCompact_closedBall _ _).prod (isCompact_sphere _ _)
  have hPne : (Metric.closedBall z₀ R ×ˢ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1).Nonempty :=
    (Metric.nonempty_closedBall.mpr hR).prod (NormedSpace.sphere_nonempty.mpr zero_le_one)
  have hfc : ContinuousOn (fun p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) =>
      Ginf (p.1, p.2, p.2)) (Metric.closedBall z₀ R ×ˢ
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    hG.continuousOn.comp (continuous_fst.prodMk
      (continuous_snd.prodMk continuous_snd)).continuousOn
      fun p hp => ⟨hball hp.1, mem_univ _⟩
  obtain ⟨p₀, hp₀, hmin⟩ := hPc.exists_isMinOn hPne hfc
  have hp₀0 : p₀.2 ≠ 0 := by
    intro h0
    have h1 := hp₀.2
    rw [h0, mem_sphere_iff_norm, sub_zero, norm_zero] at h1
    exact zero_ne_one h1
  refine ⟨Ginf (p₀.1, p₀.2, p₀.2), hGpos _ (hball hp₀.1) _ hp₀0, ?_⟩
  intro z hz v hv
  exact isMinOn_iff.1 hmin (z, v) ⟨hz, by rwa [mem_sphere_iff_norm, sub_zero]⟩

/-- A bilinear form which is `≥ μ` on unit vectors is `≥ μ |v|²`. -/
theorem le_bilin_of_unit {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (H : F →L[ℝ] F →L[ℝ] ℝ) {μ : ℝ} (hunit : ∀ u : F, ‖u‖ = 1 → μ ≤ H u u)
    (v : F) : μ * ‖v‖ ^ 2 ≤ H v v := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  have hu : ‖‖v‖⁻¹ • v‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
  have hvu : ‖v‖ • (‖v‖⁻¹ • v) = v := by rw [smul_smul, mul_inv_cancel₀ hn, one_smul]
  have hexp : H v v = ‖v‖ ^ 2 * H (‖v‖⁻¹ • v) (‖v‖⁻¹ • v) := by
    conv_lhs => rw [← hvu]
    simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hexp]
  have := hunit _ hu
  nlinarith [sq_nonneg ‖v‖]

/-- **The past ball capture** (`CentredPastChartBallStatement`), over the generic capture
child `RicciFlow.Geometry.ChartBallCaptureStatement`. See the module docstring. -/
theorem centredPastChartBall_of_capture
    (hcap : RicciFlow.Geometry.ChartBallCaptureStatement.{u} E) :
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

end RicciFlow.Bamler.Structure
