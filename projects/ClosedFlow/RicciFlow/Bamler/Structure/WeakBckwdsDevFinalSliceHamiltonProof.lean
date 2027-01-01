/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevFinalSliceSplit

/-! # Child (B2-Ham) of the final-time convergence, proved

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_weak_bckwds_pseudo`,
lines 7295–7296; Hamilton, Amer. J. Math. 117 (1995), Lemma 2.4. This file proves
`WeakBckwdsDevFinalSliceHamiltonStatement` (`WeakBckwdsDevFinalSliceSplit.lean`) from the
proved endpoint form of Hamilton's lemma, `hamiltonChartSpatial_endpointWindow`.

Given an atlas chart `c` and a compact `K ⊆ c.target ∩ c⁻¹(V)`, take an open `O ⊇ K` with
compact closure in `c.target ∩ c⁻¹(V)`, the window `η` of `metric_converges` on `closure O`
and `θ = min η (1/2)`. With `Φⱼ = chartⱼ ∘ c⁻¹`, `sⱼ = tᵢ`, the closed window `[θ, Tᵢ - tᵢ]`
inside the open window `(0, Tᵢ - tᵢ + δᵢ)`, where `δᵢ > 0` is a regularity margin at the
regular time `Tᵢ`:

* the flow is smooth on `(tᵢ, Tᵢ + δᵢ)`, since `[tᵢ, Tᵢ]` is eventually regular;
* `Φⱼ` is eventually smooth on `O` (`exhausts`);
* the limit coefficients are `≥ μ` on unit vectors over `closure O`
  (`exists_limitMetricCoord_lower`), so the order-`0` window convergence at `σ = θ` gives
  `Φⱼ^* g(tᵢ + θ) ≥ μ / 2` there, hence injectivity of `dΦⱼ` on `O`, and by
  `chartMetric_lower_forward` with the order-`0` Shi bound, ellipticity on `[θ, Tᵢ - tᵢ] × K`;
* the order-`k` window convergence at `σ = θ` bounds every spatial derivative of the
  coefficients at `θ` on `K`;
* the late-slab Shi bounds (the hypothesis) for `c⁻¹(K)` and `θ` bound every `|∇^m Rm|`.

The endpoint lemma at `τ = Tᵢ - tᵢ` is the claim.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.HamiltonChart
open scoped Manifold ContDiff Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The limit coefficients -/

/-- The coordinate expression of a limit metric is smooth at every `(σ, z, v, w)` with `z` in
the chart target (dimension `n`). -/
theorem limitMetricCoord_contDiffAt_of_mem_target_gen {n : ℕ} {Limit : Type*}
    [TopologicalSpace Limit] [ChartedSpace (EuclideanSpace ℝ (Fin n)) Limit]
    [IsManifold (𝓡 n) ∞ Limit] (metric : SmoothRiemannianMetric (𝓡 n) Limit)
    {c : OpenPartialHomeomorph Limit (EuclideanSpace ℝ (Fin n))}
    (hc : c ∈ atlas (EuclideanSpace ℝ (Fin n)) Limit)
    {y : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hy : y.2.1 ∈ c.target) :
    ContDiffAt ℝ ∞ (limitMetricCoord metric c) y := by
  have hcs : ContMDiffOn (𝓡 n) (𝓡 n) ∞ c.symm c.target :=
    contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc)
  have hB₀ : ContDiffOn ℝ ∞ (DifferentialGeometry.Geometry.pullbackMetricCoefficients metric
      c.symm) c.target :=
    DifferentialGeometry.Geometry.contDiffOn_pullback_metric_coefficients _ c.open_target hcs
  have hB : ContDiffAt ℝ ∞ (DifferentialGeometry.Geometry.pullbackMetricCoefficients metric
      c.symm) y.2.1 :=
    hB₀.contDiffAt (c.open_target.mem_nhds hy)
  have hpr : ContDiffAt ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) => q.2.1) y :=
    (contDiff_fst.comp contDiff_snd).contDiffAt
  have hR := ((hB.comp y hpr).clm_apply
    (contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).contDiffAt).clm_apply
    (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)).contDiffAt
  exact hR.congr_of_eventuallyEq (Eventually.of_forall fun q => rfl)

/-- The coordinate coefficients of a limit metric in an atlas chart have a positive lower bound
on unit vectors over a compact subset of the chart target (dimension `n ≥ 1`). -/
theorem exists_limitMetricCoord_lower {n : ℕ} {Limit : Type*} [TopologicalSpace Limit]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) Limit] [IsManifold (𝓡 n) ∞ Limit]
    (metric : SmoothRiemannianMetric (𝓡 n) Limit)
    {c : OpenPartialHomeomorph Limit (EuclideanSpace ℝ (Fin n))}
    (hc : c ∈ atlas (EuclideanSpace ℝ (Fin n)) Limit) {Q : Set (EuclideanSpace ℝ (Fin n))}
    (hQ : IsCompact Q) (hQt : Q ⊆ c.target) (hn : 0 < n) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ z ∈ Q, ∀ u : EuclideanSpace ℝ (Fin n), ‖u‖ = 1 → ∀ σ : ℝ,
      μ ≤ limitMetricCoord metric c (σ, z, u, u) := by
  rcases Q.eq_empty_or_nonempty with rfl | hQne
  · exact ⟨1, one_pos, fun z hz => absurd hz (notMem_empty z)⟩
  have _ : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; exact hn)
  have hmd : c.MDifferentiable (𝓡 n) (𝓡 n) := mdifferentiable_of_mem_atlas hc
  have hpos : ∀ z ∈ c.target, ∀ u, u ≠ 0 → 0 < limitMetricCoord metric c (0, z, u, u) := by
    intro z hz u hu
    have hbij := hmd.symm.mfderiv_bijective (x := z) (by rwa [c.symm_source])
    have hu' : mfderiv (𝓡 n) (𝓡 n) c.symm z u ≠ 0 := fun h0 =>
      hu ((injective_iff_map_eq_zero _).1 hbij.1 u h0)
    exact metric.pos _ _ hu'
  have hPc : IsCompact (Q ×ˢ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    hQ.prod (isCompact_sphere _ _)
  have hPne : (Q ×ˢ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1).Nonempty :=
    hQne.prod (NormedSpace.sphere_nonempty.mpr zero_le_one)
  have hfc : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
      limitMetricCoord metric c (0, p.1, p.2, p.2))
      (Q ×ˢ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) := by
    intro p hp
    have h := (limitMetricCoord_contDiffAt_of_mem_target_gen metric hc
      (y := (0, p.1, p.2, p.2)) (hQt hp.1)).continuousAt
    have hg : Continuous (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
        ((0 : ℝ), q.1, q.2, q.2)) :=
      continuous_const.prodMk (continuous_fst.prodMk (continuous_snd.prodMk continuous_snd))
    have hcomp : ContinuousAt (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
        limitMetricCoord metric c ((0 : ℝ), q.1, q.2, q.2)) p :=
      ContinuousAt.comp (g := limitMetricCoord metric c)
        (f := fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
          ((0 : ℝ), q.1, q.2, q.2)) (x := p) h hg.continuousAt
    exact hcomp.continuousWithinAt
  obtain ⟨p₀, hp₀, hmin⟩ := hPc.exists_isMinOn hPne hfc
  have hp₀0 : p₀.2 ≠ 0 := by
    intro h0
    have h1 := hp₀.2
    rw [h0, mem_sphere_iff_norm, sub_zero, norm_zero] at h1
    exact zero_ne_one h1
  refine ⟨_, hpos _ (hQt hp₀.1) _ hp₀0, fun z hz u hu σ => ?_⟩
  exact isMinOn_iff.1 hmin (z, u) ⟨hz, by rwa [mem_sphere_iff_norm, sub_zero]⟩

omit [FiniteDimensional ℝ E] in
/-- The chart tensor only depends on the absolute time `s + σ`. -/
theorem chartMetricTensorFamily_shift {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M] (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M) {d : ℕ}
    (Φ : EuclideanSpace ℝ (Fin d) → M) {s s' σ σ' : ℝ} (h : s + σ = s' + σ')
    (z : EuclideanSpace ℝ (Fin d)) :
    chartMetricTensorFamily g s Φ (σ, z) = chartMetricTensorFamily g s' Φ (σ', z) := by
  dsimp only [chartMetricTensorFamily]
  rw [h]

/-! ## The proof -/

/-- **Child (B2-Ham), proved.** See the module docstring. -/
theorem weakBckwdsDevFinalSliceHamilton : WeakBckwdsDevFinalSliceHamiltonStatement.{u} E := by
  intro n hdim h2n Y X D ε y U ψ hrows t ht L ξ hξ V hVo hcl hslab hdrift hshi c hc K hKW hK r
  have hn0 : 0 < n := by omega
  have hσ : Tendsto (fun j => L.subsequence (ξ j)) atTop atTop :=
    (L.strictMono.comp hξ).tendsto_atTop
  have hcs : ContMDiffOn (𝓡 n) (𝓡 n) ∞ c.symm c.target :=
    contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc)
  have hWo : IsOpen (c.target ∩ c.symm ⁻¹' V) :=
    c.continuousOn_symm.isOpen_inter_preimage c.open_target hVo
  obtain ⟨O, hOo, hKO, hOW, hOc⟩ := exists_open_between_and_isCompact_closure hK hWo hKW
  have hOt : closure O ⊆ c.target := hOW.trans inter_subset_left
  -- the window of convergence and the initial time `θ`
  obtain ⟨η, hη, hmc⟩ := L.metric_converges c hc (closure O) hOt hOc
  obtain ⟨θ, hθdef⟩ : ∃ θ : ℝ, θ = min η (1 / 2) := ⟨_, rfl⟩
  have hθ0 : 0 < θ := hθdef ▸ lt_min hη (by norm_num)
  have hθη : θ ≤ η := hθdef ▸ min_le_left _ _
  have hθ1 : θ ≤ 1 / 2 := hθdef ▸ min_le_right _ _
  have htT : ∀ i, 1 ≤ (X i).time - t i ∧ (X i).time - t i ≤ 2 := fun i => ht i
  -- regularity
  have hslabreg : ∀ᶠ j in atTop, Icc (t (L.subsequence (ξ j)))
      (X (L.subsequence (ξ j))).time ⊆ (X (L.subsequence (ξ j))).domain.regular :=
    (hσ.eventually (hrows.eventually_slice ht)).mono fun j hj =>
      (Icc_subset_Icc_left hj.1).trans (hrows.regular _)
  have hδex : ∀ j : ℕ, ∃ δ : ℝ, 0 < δ ∧ ((X (L.subsequence (ξ j))).time ∈
      (X (L.subsequence (ξ j))).domain.regular → Ioo ((X (L.subsequence (ξ j))).time - δ)
        ((X (L.subsequence (ξ j))).time + δ) ⊆ (X (L.subsequence (ξ j))).domain.regular) := by
    intro j
    by_cases hT : (X (L.subsequence (ξ j))).time ∈ (X (L.subsequence (ξ j))).domain.regular
    · obtain ⟨δ, hδ, hsub⟩ :=
        Metric.isOpen_iff.1 (X (L.subsequence (ξ j))).domain.regular_isOpen _ hT
      exact ⟨δ, hδ, fun _ => by rw [← Real.ball_eq_Ioo]; exact hsub⟩
    · exact ⟨1, one_pos, fun h => absurd h hT⟩
  choose δ hδ hδsub using hδex
  have hflow : ∀ᶠ j in atTop, RicciFlow.Geometry.Flow.IsRicciFlowOn
      (X (L.subsequence (ξ j))).data.S.base.metric
      (Ioo (t (L.subsequence (ξ j)) + 0) (t (L.subsequence (ξ j)) +
        ((X (L.subsequence (ξ j))).time - t (L.subsequence (ξ j)) + δ j))) := by
    filter_upwards [hslabreg] with j hj
    have hTt := (htT (L.subsequence (ξ j))).1
    have hTreg := hj ⟨by linarith, le_rfl⟩
    refine isRicciFlowOn_of_isOpen_subset_regular (X _).data.isSolution isOpen_Ioo ?_
    intro x hx
    rcases le_or_gt x (X (L.subsequence (ξ j))).time with h | h
    · exact hj ⟨by linarith [hx.1], h⟩
    · exact hδsub j hTreg ⟨by linarith [hδ j], by linarith [hx.2]⟩
  -- smoothness of the charts
  have hsm : ∀ᶠ j in atTop, ContMDiffOn (𝓡 n) 𝓘(ℝ, E) ∞ (L.chart (ξ j) ∘ c.symm) O := by
    filter_upwards [hξ.tendsto_atTop.eventually (L.exhausts _ hcl)] with j hj z hz
    have hzW := hOW (subset_closure hz)
    have hd : c.symm z ∈ L.domain (ξ j) := hj (subset_closure hzW.2)
    exact (((L.chart_smooth (ξ j)).contMDiffAt ((L.domain_open (ξ j)).mem_nhds hd)).comp z
      (hcs.contMDiffAt (c.open_target.mem_nhds hzW.1))).contMDiffWithinAt
  -- ellipticity at the initial time
  obtain ⟨μ, hμ, hμle⟩ := exists_limitMetricCoord_lower L.metric hc hOc hOt hn0
  obtain ⟨k0, hk0⟩ := hmc 0 (μ / 2) (by positivity)
  have hlowO : ∀ᶠ j in atTop, ∀ z ∈ closure O, ∀ v : EuclideanSpace ℝ (Fin n),
      μ / 2 * ‖v‖ ^ 2 ≤ chartMetricTensorFamily (X (L.subsequence (ξ j))).data.S.base.metric
        (t (L.subsequence (ξ j))) (L.chart (ξ j) ∘ c.symm) (θ, z) v v := by
    filter_upwards [hξ.tendsto_atTop.eventually_ge_atTop k0] with j hj z hz
    refine le_bilin_of_unit _ fun w hw => ?_
    have hmem : ((θ, z, w, w) : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
        EuclideanSpace ℝ (Fin n)) ∈ Icc (-η) η ×ˢ (closure O ×ˢ
          (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1)) :=
      ⟨⟨by linarith, hθη⟩, hz, by simp [hw], by simp [hw]⟩
    have h0 := hk0 (ξ j) hj 0 le_rfl _ hmem
    simp only [mapDerivNorm, norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h0
    have h4 := (abs_le.mp h0).1
    have hL := hμle z hz w hw θ
    have hR : rowMetricCoord (X (L.subsequence (ξ j))).data.S.base.metric
        (t (L.subsequence (ξ j))) (L.chart (ξ j)) c (θ, z, w, w) =
        chartMetricTensorFamily (X (L.subsequence (ξ j))).data.S.base.metric
          (t (L.subsequence (ξ j))) (L.chart (ξ j) ∘ c.symm) (θ, z) w w := rfl
    rw [hR] at h4
    linarith
  have hinj : ∀ᶠ j in atTop, ∀ z ∈ O, Function.Injective (mfderiv (𝓡 n) 𝓘(ℝ, E)
      (L.chart (ξ j) ∘ c.symm) z) := by
    filter_upwards [hlowO] with j hj z hz
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have h1 := hj z (subset_closure hz) v
    have h2 : chartMetricTensorFamily (X (L.subsequence (ξ j))).data.S.base.metric
        (t (L.subsequence (ξ j))) (L.chart (ξ j) ∘ c.symm) (θ, z) v v =
        ((X (L.subsequence (ξ j))).data.S.base.metric (t (L.subsequence (ξ j)) + θ)).inner
          ((L.chart (ξ j) ∘ c.symm) z)
          (mfderiv (𝓡 n) 𝓘(ℝ, E) (L.chart (ξ j) ∘ c.symm) z v)
          (mfderiv (𝓡 n) 𝓘(ℝ, E) (L.chart (ξ j) ∘ c.symm) z v) := rfl
    rw [h2, hv] at h1
    simp only [map_zero] at h1
    by_contra hv0
    have : 0 < μ / 2 * ‖v‖ ^ 2 := mul_pos (by positivity) (pow_pos (norm_pos_iff.2 hv0) 2)
    exact (not_le.2 this) h1
  -- spatial bounds at the initial time
  have hbase : ∀ k : ℕ, ∃ C : ℝ, ∀ᶠ j in atTop, ∀ z ∈ K,
      ‖iteratedFDeriv ℝ k (fun z' => chartMetricTensorFamily
        (X (L.subsequence (ξ j))).data.S.base.metric (t (L.subsequence (ξ j)))
        (L.chart (ξ j) ∘ c.symm) (θ, z')) z‖ ≤ C := by
    intro k
    obtain ⟨B4, hB4def⟩ : ∃ B4 : Set (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
        EuclideanSpace ℝ (Fin n)), B4 = Icc (-η) η ×ˢ (closure O ×ˢ
          (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1)) := ⟨_, rfl⟩
    have hB4 : IsCompact B4 := hB4def ▸
      isCompact_Icc.prod (hOc.prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)))
    obtain ⟨Ci, hCi⟩ := hB4.exists_bound_of_continuousOn (f := fun y =>
        iteratedFDeriv ℝ k (limitMetricCoord L.metric c) y) fun y hy => by
      rw [hB4def] at hy
      exact ((limitMetricCoord_contDiffAt_of_mem_target_gen L.metric hc
        (hOt hy.2.1)).continuousAt_iteratedFDeriv
          (by exact_mod_cast le_top)).continuousWithinAt
    obtain ⟨k1, hk1⟩ := hmc k 1 one_pos
    refine ⟨1 + max Ci 0, ?_⟩
    filter_upwards [hξ.tendsto_atTop.eventually_ge_atTop k1, hsm, hflow, hslabreg] with
      j hj hsmj hflj hregj z hz
    have hT1 := (htT (L.subsequence (ξ j))).1
    have hSo : IsOpen (Ioo (0 : ℝ) ((X (L.subsequence (ξ j))).time - t (L.subsequence (ξ j)))
        ×ˢ (O ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))))) :=
      isOpen_Ioo.prod (hOo.prod isOpen_univ)
    have hrow : ContDiffOn ℝ ∞ (rowMetricCoord (X (L.subsequence (ξ j))).data.S.base.metric
        (t (L.subsequence (ξ j))) (L.chart (ξ j)) c)
        (Ioo (0 : ℝ) ((X (L.subsequence (ξ j))).time - t (L.subsequence (ξ j))) ×ˢ
          (O ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))))) :=
      fun y hy => (ClosedUnitRicciSource.rowMetricCoord_contDiffAt_of_regular _
        (L.chart (ξ j)) c (hregj ⟨by linarith [hy.1.1], by linarith [hy.1.2]⟩)
        ((hsmj y.2.1 hy.2.1).contMDiffAt (hOo.mem_nhds hy.2.1))).contDiffWithinAt
    have hG := chartMetricTensorFamily_contDiffOn_window hflj hOo hsmj
    have hzW : (θ, z) ∈ Ioo (0 : ℝ) ((X (L.subsequence (ξ j))).time - t (L.subsequence (ξ j)) +
        δ j) ×ˢ O := ⟨⟨hθ0, by linarith [hδ j]⟩, hKO hz⟩
    have hH : ContDiffAt ℝ ∞ (fun z' => chartMetricTensorFamily
        (X (L.subsequence (ξ j))).data.S.base.metric (t (L.subsequence (ξ j)))
        (L.chart (ξ j) ∘ c.symm) (θ, z')) z :=
      contDiffAt_space (q := (θ, z)) (hG.contDiffAt ((isOpen_Ioo.prod hOo).mem_nhds hzW))
    refine norm_iteratedFDeriv_bilin_le hH k (by positivity) fun v w hv hw => ?_
    let L4 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin n) ×
        EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) :=
      (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
        EuclideanSpace ℝ (Fin n))).comp (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n))
          (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))
    obtain ⟨c0, hc0⟩ : ∃ c0 : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
        EuclideanSpace ℝ (Fin n), c0 = (θ, 0, v, w) := ⟨_, rfl⟩
    have hLy : ∀ y, L4 y + c0 = (θ, y, v, w) := fun y => by
      simp [L4, hc0]
    have hfun : (fun y => chartMetricTensorFamily (X (L.subsequence (ξ j))).data.S.base.metric
        (t (L.subsequence (ξ j))) (L.chart (ξ j) ∘ c.symm) (θ, y) v w) =
        fun y => rowMetricCoord (X (L.subsequence (ξ j))).data.S.base.metric
          (t (L.subsequence (ξ j))) (L.chart (ξ j)) c (L4 y + c0) := by
      funext y
      rw [hLy y]
      rfl
    have hθT : θ ∈ Ioo (0 : ℝ) ((X (L.subsequence (ξ j))).time - t (L.subsequence (ξ j))) :=
      ⟨hθ0, by linarith⟩
    have hmemS : L4 z + c0 ∈ Ioo (0 : ℝ) ((X (L.subsequence (ξ j))).time -
        t (L.subsequence (ξ j))) ×ˢ (O ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n) ×
          EuclideanSpace ℝ (Fin n)))) := by
      rw [hLy z]
      exact ⟨hθT, hKO hz, mem_univ _⟩
    have h1 := norm_iteratedFDeriv_comp_add_clm_le hSo hrow L4 c0 hmemS k
    have hL4 : ‖L4‖ ≤ 1 :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans ((mul_le_mul
        (ContinuousLinearMap.norm_inr_le_one ℝ _ _) (ContinuousLinearMap.norm_inl_le_one ℝ _ _)
        (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
    have hLk : ‖L4‖ ^ k ≤ 1 := pow_le_one₀ (norm_nonneg _) hL4
    rw [hfun]
    refine h1.trans ((mul_le_of_le_one_right (norm_nonneg _) hLk).trans ?_)
    rw [hLy z]
    have hx : ((θ, z, v, w) : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
        EuclideanSpace ℝ (Fin n)) ∈ B4 := by
      rw [hB4def]
      exact ⟨⟨by linarith, hθη⟩, subset_closure (hKO hz), mem_closedBall_zero_iff.2 hv.le,
        mem_closedBall_zero_iff.2 hw.le⟩
    have h2 := hk1 (ξ j) hj k le_rfl _ (hB4def ▸ hx)
    simp only [mapDerivNorm] at h2
    have hRx : ContDiffAt ℝ ∞ (rowMetricCoord (X (L.subsequence (ξ j))).data.S.base.metric
        (t (L.subsequence (ξ j))) (L.chart (ξ j)) c) (θ, z, v, w) :=
      hrow.contDiffAt (hSo.mem_nhds ⟨hθT, hKO hz, mem_univ _⟩)
    have hIx : ContDiffAt ℝ ∞ (limitMetricCoord L.metric c) (θ, z, v, w) :=
      limitMetricCoord_contDiffAt_of_mem_target_gen L.metric hc (hOt (subset_closure (hKO hz)))
    have hsplit : rowMetricCoord (X (L.subsequence (ξ j))).data.S.base.metric
        (t (L.subsequence (ξ j))) (L.chart (ξ j)) c =
        (fun y => rowMetricCoord (X (L.subsequence (ξ j))).data.S.base.metric
          (t (L.subsequence (ξ j))) (L.chart (ξ j)) c y - limitMetricCoord L.metric c y) +
        fun y => limitMetricCoord L.metric c y := by
      funext y
      simp
    rw [hsplit, iteratedFDeriv_add_apply ((hRx.sub hIx).of_le (natCast_le_infty k))
      (hIx.of_le (natCast_le_infty k))]
    exact (norm_add_le _ _).trans (add_le_add h2 ((hCi _ hx).trans (le_max_left _ _)))
  -- the curvature input
  have hcd : ∀ m : ℕ, ∃ C : ℝ, ∀ᶠ j in atTop, ∀ z ∈ K,
      ∀ σ ∈ Icc θ ((X (L.subsequence (ξ j))).time - t (L.subsequence (ξ j))),
      curvDerivNorm m ((X (L.subsequence (ξ j))).data.S.base.metric
        (t (L.subsequence (ξ j)) + σ)) ((L.chart (ξ j) ∘ c.symm) z) ≤ C := by
    intro m
    have hKV : c.symm '' K ⊆ V := by
      rintro _ ⟨z, hz, rfl⟩
      exact (hKW hz).2
    have hKc : IsCompact (c.symm '' K) :=
      hK.image_of_continuousOn (c.continuousOn_symm.mono fun z hz => (hKW hz).1)
    obtain ⟨C, hC⟩ := hshi (c.symm '' K) hKV hKc θ hθ0 m
    refine ⟨C, hC.mono fun j hj z hz σ hσ => ?_⟩
    have h := hj (c.symm z) ⟨z, hz, rfl⟩ (t (L.subsequence (ξ j)) + σ)
      ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
    rw [nablaKRm04NormSqIntrinsic_eq_curvDerivNormSq] at h
    exact h
  -- ellipticity on the window
  obtain ⟨A, hA⟩ := hcd 0
  obtain ⟨cA, hcAdef⟩ : ∃ cA : ℝ,
      cA = 2 * (|(Module.finrank ℝ E : ℝ) - 1| * max A 0) := ⟨_, rfl⟩
  have hcA0 : 0 ≤ cA := hcAdef ▸ by positivity
  have hlam : 0 < Real.exp (-(cA * 2)) * (μ / 2) := by positivity
  have hlow : ∀ᶠ j in atTop, ∀ q ∈ Icc θ ((X (L.subsequence (ξ j))).time -
      t (L.subsequence (ξ j))) ×ˢ K, ∀ v : EuclideanSpace ℝ (Fin n),
      Real.exp (-(cA * 2)) * (μ / 2) * ‖v‖ ^ 2 ≤ chartMetricTensorFamily
        (X (L.subsequence (ξ j))).data.S.base.metric (t (L.subsequence (ξ j)))
        (L.chart (ξ j) ∘ c.symm) q v v := by
    filter_upwards [hflow, hlowO, hA] with j hfj hlj hAj q hq v
    have h := chartMetric_lower_forward (a := θ)
      (b := (X (L.subsequence (ξ j))).time - t (L.subsequence (ξ j))) hθ0
      (by linarith [hδ j]) hfj (L.chart (ξ j) ∘ c.symm) q.2 (by positivity : (0 : ℝ) ≤ μ / 2)
      (fun σ hσ => hAj q.2 hq.2 σ hσ) (hlj q.2 (subset_closure (hKO hq.2))) q.1 hq.1 v
    rw [← hcAdef] at h
    refine le_trans ?_ h
    have hb2 : (X (L.subsequence (ξ j))).time - t (L.subsequence (ξ j)) - θ ≤ 2 := by
      linarith [(htT (L.subsequence (ξ j))).2]
    have he : Real.exp (-(cA * 2)) ≤ Real.exp (-(cA *
        ((X (L.subsequence (ξ j))).time - t (L.subsequence (ξ j)) - θ))) :=
      Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left hb2 hcA0))
    have hm := mul_le_mul_of_nonneg_right he (by positivity : (0 : ℝ) ≤ μ / 2 * ‖v‖ ^ 2)
    linarith
  -- Hamilton up to the final time
  obtain ⟨C, hC⟩ := hamiltonChartSpatial_endpointWindow (E := E)
    (M := fun j => (X (L.subsequence (ξ j))).data.M)
    (fun j => (X (L.subsequence (ξ j))).data.S.base.metric) (fun j => t (L.subsequence (ξ j)))
    (fun j => L.chart (ξ j) ∘ c.symm) (U := O) (K := K) (a := θ) (a' := 0) (B := 2)
    (fun j => (X (L.subsequence (ξ j))).time - t (L.subsequence (ξ j)))
    (fun j => (X (L.subsequence (ξ j))).time - t (L.subsequence (ξ j)) + δ j)
    hdim.symm hθ0 (fun j => (htT _).2) (fun j => by linarith [hδ j]) hOo hKO hflow hsm hinj
    hlam hlow hbase hcd r
  refine ⟨C, hC.mono fun j hj z hz => ?_⟩
  have h := hj z hz _ ⟨by linarith [(htT (L.subsequence (ξ j))).1], le_rfl⟩
  have hfun : (fun z' => chartMetricTensorFamily (X (L.subsequence (ξ j))).data.S.base.metric
      (X (L.subsequence (ξ j))).time (L.chart (ξ j) ∘ c.symm) (0, z')) =
      fun z' => chartMetricTensorFamily (X (L.subsequence (ξ j))).data.S.base.metric
        (t (L.subsequence (ξ j))) (L.chart (ξ j) ∘ c.symm)
        ((X (L.subsequence (ξ j))).time - t (L.subsequence (ξ j)), z') := by
    funext z'
    exact chartMetricTensorFamily_shift _ _ (by ring) z'
  rw [hfun]
  exact h

end RicciFlow.Bamler.Structure
