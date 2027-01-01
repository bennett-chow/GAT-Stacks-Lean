/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevFinalWindowShiBall
import RicciFlow.Bamler.Structure.WeakBckwdsDevSectorOpenProof
import RicciFlow.Bamler.Structure.RowSliceGenChartBallsKids
import RicciFlow.Bamler.Structure.CentredShiChildrenProof

/-! # Child 4b-P1 proved: slice capture by the chart images of an enlarged `V'`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_weak_bckwds_pseudo`,
line 7294.

* **P1a** `finalWindowShi_exists_sliceCover` (generic topology): a compact `closure V` inside an
  open `S` of an `ℝⁿ`-manifold is covered by finitely many coordinate balls
  `(chartAt x).source ∩ (chartAt x)⁻¹ B(x̂, rₓ)`, `x ∈ closure V`, with `B̄(x̂, 4rₓ)` in the chart
  target and its preimage in `S`; and `V' = ⋃ (V ∪ (chartAt x).symm B(x̂, 3rₓ))` is open,
  preconnected, contains `x₀`, has compact closure in `S`, and contains every
  `(chartAt x).symm B̄(x̂, 2rₓ)`.
* **P1b** `weakBckwdsDevFinalWindowSliceCapture` (`WeakBckwdsDevFinalWindowSliceCaptureStatement`):
  with `S` the sector (open, `weakBckwdsDevSectorOpen`), the coefficient lower bound
  `exists_pullback_coeff_lower_gen`, the slice convergence `metric_converges` at offset `0`, and
  `chartBallCapture'`, as in `centredPastChartBallGen_of_capture'` (`HLimGenShiPastBall.lean`),
  but at the slice itself and with the captured points in `closure V'`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

/-! ## P1a: the enlarged set and its coordinate cover -/

/-- **P1a: an admissible enlargement with a coordinate cover.** See the module docstring. -/
theorem finalWindowShi_exists_sliceCover {n : ℕ} {Lim : Type*} [TopologicalSpace Lim]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) Lim] [T2Space Lim] {S V : Set Lim} {x₀ : Lim}
    (hS : IsOpen S) (hVo : IsOpen V) (hVc : IsPreconnected V) (hx₀ : x₀ ∈ V)
    (hcl : IsCompact (closure V)) (hsub : closure V ⊆ S) :
    ∃ (t : Finset Lim) (r : Lim → ℝ), (∀ x, 0 < r x) ∧
      (∀ x, Metric.closedBall (chartAt (EuclideanSpace ℝ (Fin n)) x x) (4 * r x) ⊆
        (chartAt (EuclideanSpace ℝ (Fin n)) x).target) ∧
      closure V ⊆ ⋃ x ∈ t, (chartAt (EuclideanSpace ℝ (Fin n)) x).source ∩
        chartAt (EuclideanSpace ℝ (Fin n)) x ⁻¹'
          Metric.ball (chartAt (EuclideanSpace ℝ (Fin n)) x x) (r x) ∧
      ∃ V' : Set Lim, IsOpen V' ∧ IsPreconnected V' ∧ x₀ ∈ V' ∧ IsCompact (closure V') ∧
        closure V' ⊆ S ∧ ∀ x ∈ t, (chartAt (EuclideanSpace ℝ (Fin n)) x).symm ''
          Metric.closedBall (chartAt (EuclideanSpace ℝ (Fin n)) x x) (2 * r x) ⊆ V' := by
  classical
  set c : Lim → OpenPartialHomeomorph Lim (EuclideanSpace ℝ (Fin n)) :=
    fun x => chartAt (EuclideanSpace ℝ (Fin n)) x with hc
  have hloc : ∀ x, ∃ r : ℝ, 0 < r ∧ Metric.closedBall (c x x) (4 * r) ⊆ (c x).target ∧
      (x ∈ S → (c x).symm '' Metric.closedBall (c x x) (4 * r) ⊆ S) := by
    intro x
    have hmem : c x x ∈ (c x).target := (c x).map_source (mem_chart_source _ x)
    by_cases hxS : x ∈ S
    · have hWo : IsOpen ((c x).target ∩ (c x).symm ⁻¹' S) := (c x).isOpen_inter_preimage_symm hS
      have hW : c x x ∈ (c x).target ∩ (c x).symm ⁻¹' S :=
        ⟨hmem, by simpa only [mem_preimage, (c x).left_inv (mem_chart_source _ x)] using hxS⟩
      obtain ⟨ε, hε, hεW⟩ := Metric.isOpen_iff.mp hWo _ hW
      have hB : Metric.closedBall (c x x) (4 * (ε / 8)) ⊆ (c x).target ∩ (c x).symm ⁻¹' S :=
        (Metric.closedBall_subset_ball (by linarith)).trans hεW
      exact ⟨ε / 8, by positivity, fun z hz => (hB hz).1,
        fun _ => by rintro _ ⟨z, hz, rfl⟩; exact (hB hz).2⟩
    · obtain ⟨ε, hε, hεt⟩ := Metric.isOpen_iff.mp (c x).open_target _ hmem
      exact ⟨ε / 8, by positivity, (Metric.closedBall_subset_ball (by linarith)).trans hεt,
        fun h => absurd h hxS⟩
  choose r hr hrt hrS using hloc
  have hsubt : ∀ x {a : ℝ}, a ≤ 4 * r x → Metric.closedBall (c x x) a ⊆ (c x).target :=
    fun x a ha => (Metric.closedBall_subset_closedBall ha).trans (hrt x)
  let O : Lim → Set Lim := fun x => (c x).source ∩ (c x) ⁻¹' Metric.ball (c x x) (r x)
  have hOn : ∀ x ∈ closure V, O x ∈ 𝓝 x := fun x _ =>
    ((c x).isOpen_inter_preimage Metric.isOpen_ball).mem_nhds
      ⟨mem_chart_source _ x, Metric.mem_ball_self (hr x)⟩
  obtain ⟨t, htV, htK⟩ := hcl.elim_nhds_subcover O hOn
  -- the pieces
  let P : Lim → Set Lim := fun x => (c x).symm '' Metric.ball (c x x) (3 * r x)
  let K3 : Lim → Set Lim := fun x => (c x).symm '' Metric.closedBall (c x x) (3 * r x)
  have hball3 : ∀ x, Metric.ball (c x x) (3 * r x) ⊆ (c x).target := fun x =>
    Metric.ball_subset_closedBall.trans (hsubt x (by linarith [hr x]))
  have hPo : ∀ x, IsOpen (P x) := by
    intro x
    change IsOpen ((c x).symm '' Metric.ball (c x x) (3 * r x))
    rw [(c x).symm_image_eq_source_inter_preimage (hball3 x)]
    exact (c x).isOpen_inter_preimage Metric.isOpen_ball
  have hPc : ∀ x, IsPreconnected (P x) := fun x =>
    (convex_ball _ _).isPreconnected.image _ ((c x).continuousOn_symm.mono (hball3 x))
  have hxP : ∀ x, x ∈ P x := fun x =>
    ⟨c x x, Metric.mem_ball_self (by linarith [hr x]), (c x).left_inv (mem_chart_source _ x)⟩
  have hK3 : ∀ x, IsCompact (K3 x) := fun x =>
    (isCompact_closedBall _ _).image_of_continuousOn
      ((c x).continuousOn_symm.mono (hsubt x (by linarith [hr x])))
  have hPK3 : ∀ x, P x ⊆ K3 x := fun x => image_mono Metric.ball_subset_closedBall
  have hK3S : ∀ x ∈ t, K3 x ⊆ S := fun x hx =>
    (image_mono (Metric.closedBall_subset_closedBall (by linarith [hr x]))).trans
      (hrS x (hsub (htV x hx)))
  -- the enlarged set
  let F : Set (Set Lim) := insert V ((fun x => V ∪ P x) '' (t : Set Lim))
  have hF0 : ∀ s ∈ F, x₀ ∈ s := by
    rintro s (rfl | ⟨x, -, rfl⟩)
    · exact hx₀
    · exact Or.inl hx₀
  have hFc : ∀ s ∈ F, IsPreconnected s := by
    rintro s (rfl | ⟨x, hx, rfl⟩)
    · exact hVc
    · have hne : (V ∩ P x).Nonempty := by
        obtain ⟨z, hz⟩ := mem_closure_iff.1 (htV x hx) (P x) (hPo x) (hxP x)
        exact ⟨z, hz.2, hz.1⟩
      exact hVc.union' hne (hPc x)
  have hFo : ∀ s ∈ F, IsOpen s := by
    rintro s (rfl | ⟨x, -, rfl⟩)
    · exact hVo
    · exact hVo.union (hPo x)
  set V' := ⋃₀ F with hV'
  have hPV' : ∀ x ∈ t, P x ⊆ V' := fun x hx z hz =>
    ⟨V ∪ P x, mem_insert_of_mem _ ⟨x, hx, rfl⟩, Or.inr hz⟩
  set B : Set Lim := closure V ∪ ⋃ x ∈ t, K3 x with hB
  have hBc : IsCompact B := hcl.union (t.isCompact_biUnion fun x _ => hK3 x)
  have hV'B : V' ⊆ B := by
    rintro z ⟨s, (rfl | ⟨x, hx, rfl⟩), hz⟩
    · exact Or.inl (subset_closure hz)
    · rcases hz with hz | hz
      · exact Or.inl (subset_closure hz)
      · exact Or.inr (mem_biUnion hx (hPK3 x hz))
  have hclB : closure V' ⊆ B := closure_minimal hV'B hBc.isClosed
  refine ⟨t, r, hr, hrt, htK, V', isOpen_sUnion hFo, isPreconnected_sUnion x₀ F hF0 hFc,
    ⟨V, mem_insert _ _, hx₀⟩, hBc.of_isClosed_subset isClosed_closure hclB, ?_, ?_⟩
  · refine hclB.trans (union_subset hsub ?_)
    exact iUnion₂_subset fun x hx => hK3S x hx
  · intro x hx
    refine (image_mono ?_).trans (hPV' x hx)
    exact Metric.closedBall_subset_ball (by linarith [hr x])

/-! ## P1b: the capture -/

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Child 4b-P1, proved** (`WeakBckwdsDevFinalWindowSliceCaptureStatement`). See the module
docstring. -/
theorem weakBckwdsDevFinalWindowSliceCapture :
    WeakBckwdsDevFinalWindowSliceCaptureStatement.{u} E := by
  classical
  intro n hdim h2n X y t L ξ hξ θ₀ x₀ V hVo hVc hx₀ hcl hsub
  have hSo : IsOpen (L.sector θ₀) := weakBckwdsDevSectorOpen n h2n X y t L θ₀
  obtain ⟨T, r, hr, hrt, hcov, V', hV'o, hV'c, hx₀', hcl', hsub', hV'⟩ :=
    finalWindowShi_exists_sliceCover (n := n) hSo hVo hVc hx₀ hcl hsub
  set c : L.Limit → OpenPartialHomeomorph L.Limit (EuclideanSpace ℝ (Fin n)) :=
    fun x => chartAt (EuclideanSpace ℝ (Fin n)) x with hc
  have hca : ∀ x, c x ∈ atlas (EuclideanSpace ℝ (Fin n)) L.Limit := fun x => chart_mem_atlas _ x
  have hcs : ∀ x, ContMDiffOn (𝓡 n) (𝓡 n) ∞ (c x).symm (c x).target := fun x =>
    contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (hca x))
  have hsubt : ∀ x {a : ℝ}, a ≤ 4 * r x → Metric.closedBall (c x x) a ⊆ (c x).target :=
    fun x a ha => (Metric.closedBall_subset_closedBall ha).trans (hrt x)
  have hcomp : ∀ x {a : ℝ}, a ≤ 4 * r x →
      IsCompact ((c x).symm '' Metric.closedBall (c x x) a) := fun x a ha =>
    (isCompact_closedBall _ _).image_of_continuousOn ((hcs x).continuousOn.mono (hsubt x ha))
  choose ηx hηx hconvx using fun x => L.metric_converges (c x) (hca x) _
    (hsubt x (a := 2 * r x) (by linarith [hr x])) (isCompact_closedBall _ _)
  choose μx hμx hμle using fun x => exists_pullback_coeff_lower_gen L.metric (hca x)
    (R := 2 * r x) (by linarith [hr x]) (hsubt x (by linarith [hr x])) (by omega)
  have hpos : ∀ x, 0 < Real.sqrt (μx x / 2) * r x := fun x => by
    have := Real.sqrt_pos.2 (half_pos (hμx x))
    have := hr x
    positivity
  obtain ⟨ρ, hρ, hρle⟩ := exists_pos_le_of_finset T
    (fun x => Real.sqrt (μx x / 2) * r x / 2) fun x _ => by linarith [hpos x]
  refine ⟨V', hV'o, hV'c, hx₀', hcl', hsub', ρ, hρ, ?_⟩
  have hξt : Tendsto ξ atTop atTop := hξ.tendsto_atTop
  have hev : ∀ x ∈ T, ∀ᶠ j in atTop,
      (c x).symm '' Metric.closedBall (c x x) (3 * r x) ⊆ L.domain (ξ j) ∧
      ∀ z ∈ Metric.closedBall (c x x) (2 * r x), ∀ v, μx x / 2 * ‖v‖ ^ 2 ≤
        pullbackMetricCoefficients
          ((X (L.subsequence (ξ j))).data.S.base.metric (t (L.subsequence (ξ j))))
          (L.chart (ξ j) ∘ (c x).symm) z v v := by
    intro x _
    obtain ⟨k0, hk0⟩ := hconvx x 0 (μx x / 2) (half_pos (hμx x))
    filter_upwards [hξt.eventually (L.exhausts _ (hcomp x (a := 3 * r x) (by linarith [hr x]))),
      hξt.eventually (eventually_ge_atTop k0)] with j hjD hjk
    refine ⟨hjD, fun z hz => le_bilin_of_unit _ fun u hu => ?_⟩
    have hmem : ((0, z, u, u) : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
        EuclideanSpace ℝ (Fin n)) ∈ Icc (-ηx x) (ηx x) ×ˢ (Metric.closedBall (c x x) (2 * r x) ×ˢ
          (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1)) :=
      ⟨⟨by linarith [hηx x], (hηx x).le⟩, hz, by simp [hu], by simp [hu]⟩
    have h0 := hk0 (ξ j) hjk 0 le_rfl _ hmem
    simp only [mapDerivNorm, norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h0
    have h4 := (abs_le.mp h0).1
    have hR : rowMetricCoord (X (L.subsequence (ξ j))).data.S.base.metric
        (t (L.subsequence (ξ j))) (L.chart (ξ j)) (c x) (0, z, u, u) =
        pullbackMetricCoefficients
          ((X (L.subsequence (ξ j))).data.S.base.metric (t (L.subsequence (ξ j))))
          (L.chart (ξ j) ∘ (c x).symm) z u u := by
      change ((X (L.subsequence (ξ j))).data.S.base.metric (t (L.subsequence (ξ j)) + 0)).inner
        _ _ _ = _
      rw [add_zero]
      rfl
    have hL : limitMetricCoord L.metric (c x) (0, z, u, u) =
        pullbackMetricCoefficients L.metric (c x).symm z u u := rfl
    rw [hR, hL] at h4
    have h3 := hμle x z hz u hu
    linarith
  filter_upwards [(Filter.eventually_all_finset T).2 hev] with j hj
  intro w hw p hp
  obtain ⟨x, hxT, hwO⟩ := mem_iUnion₂.1 (hcov hw)
  obtain ⟨hjD, hjL⟩ := hj x hxT
  set zw := c x w with hzw
  have hzb : dist zw (c x x) < r x := hwO.2
  have hΦ : ContMDiffOn (𝓡 n) 𝓘(ℝ, E) ∞ (L.chart (ξ j) ∘ (c x).symm)
      (Metric.ball (c x x) (3 * r x)) :=
    (L.chart_smooth (ξ j)).comp ((hcs x).mono (Metric.ball_subset_closedBall.trans
      (hsubt x (by linarith [hr x])))) fun z hz =>
        hjD ⟨z, Metric.ball_subset_closedBall hz, rfl⟩
  have hb3 : Metric.closedBall zw (r x) ⊆ Metric.ball (c x x) (3 * r x) := by
    intro z hz
    rw [Metric.mem_ball]
    linarith [dist_triangle z zw (c x x), Metric.mem_closedBall.1 hz, hr x]
  have hb2 : Metric.closedBall zw (r x) ⊆ Metric.closedBall (c x x) (2 * r x) := by
    intro z hz
    rw [Metric.mem_closedBall]
    linarith [dist_triangle z zw (c x x), Metric.mem_closedBall.1 hz]
  have hzx : (L.chart (ξ j) ∘ (c x).symm) zw = L.chart (ξ j) w := by
    simp only [Function.comp_apply, hzw, (c x).left_inv hwO.1]
  have hlt : riemannianEDistOf (I := 𝓘(ℝ, E))
      ((X (L.subsequence (ξ j))).data.S.base.metric (t (L.subsequence (ξ j))))
      ((L.chart (ξ j) ∘ (c x).symm) zw) p < ENNReal.ofReal (Real.sqrt (μx x / 2) * r x) := by
    rw [hzx]
    refine lt_of_le_of_lt hp ((ENNReal.ofReal_lt_ofReal_iff (hpos x)).2 ?_)
    linarith [hρle x hxT, hpos x]
  obtain ⟨z, hz, hzp⟩ := RicciFlow.Geometry.chartBallCapture'.{u} E n
    (X (L.subsequence (ξ j))).data.M
    ((X (L.subsequence (ξ j))).data.S.base.metric (t (L.subsequence (ξ j))))
    (L.chart (ξ j) ∘ (c x).symm) (Metric.ball (c x x) (3 * r x)) zw (r x) (μx x / 2)
    hdim.symm Metric.isOpen_ball hΦ (half_pos (hμx x)) hb3 (fun z hz => hjL z (hb2 hz)) p hlt
  exact ⟨(c x).symm z, subset_closure (hV' x hxT ⟨z, hb2 hz, rfl⟩), hzp⟩

/-- **Child 4b (`WeakBckwdsDevFinalWindowShiStatement`), closed.** -/
theorem weakBckwdsDevFinalWindowShi : WeakBckwdsDevFinalWindowShiStatement.{u} E :=
  weakBckwdsDevFinalWindowShi_of_children
    (weakBckwdsDevFinalWindowParabolicBall_of_sliceCapture weakBckwdsDevFinalWindowSliceCapture)
    closedRowShiTimeLipschitz

end RicciFlow.Bamler.Structure
