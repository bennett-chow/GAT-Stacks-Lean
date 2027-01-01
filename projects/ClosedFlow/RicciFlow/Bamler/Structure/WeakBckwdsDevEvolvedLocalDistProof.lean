/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevEvolvedDistProof

/-! # Child (B3a-loc) of the evolved charts, proved

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_weak_bckwds_pseudo`,
line 7292. `weakBckwdsDevEvolvedLocalDist` proves `WeakBckwdsDevEvolvedLocalDistStatement`
(`WeakBckwdsDevEvolvedDistProof.lean`) with no children.

About `w ∈ V` take the atlas chart `c` at `w` and `B(c w, 4s) ⊆ c.target ∩ c⁻¹'V`. The limit
coefficients `(c⁻¹)^* g∞` are bounded by `C` on `B̄(c w, s) × B̄(0, 1)²` (continuity,
compactness); `metric_converges` at order `0`, `σ = 0` makes the coefficients of
`(chartⱼ ∘ c⁻¹)^* g_{tᵢ}` at most `C + 1` on unit vectors, and the drift (B1) at `λ = 1` makes
those of `g_{Tᵢ}` at most `2 (C + 1)`. With `chartⱼ ∘ c⁻¹` eventually smooth on `B(c w, 2s)`
(`exhausts`), the segment bound gives `d_{Tᵢ}(chartⱼ w, chartⱼ w') ≤ √(2 (C + 1)) s` for
`w' ∈ O = c.source ∩ c⁻¹(B(c w, s))`.

`weakBckwdsDevEvolvedCharts_of_finalSlice_transfer` closes the parent (3B) over (B2) and (B5).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry
open scoped Manifold ContDiff Topology ENNReal
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A bilinear form which is `≤ Λ` on unit vectors is `≤ Λ |v|²`. -/
theorem weakBckwdsDev_bilin_le_of_unit {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (H : F →L[ℝ] F →L[ℝ] ℝ) {Λ : ℝ} (hunit : ∀ u : F, ‖u‖ = 1 → H u u ≤ Λ)
    (v : F) : H v v ≤ Λ * ‖v‖ ^ 2 := by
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

/-- **Child (B3a-loc), proved.** See the module docstring. -/
theorem weakBckwdsDevEvolvedLocalDist : WeakBckwdsDevEvolvedLocalDistStatement.{u} E := by
  intro n hdim h2n Y X D ε y U ψ hrows t ht L ξ hξ V hVo hcl hdrift w hw
  set c := chartAt (EuclideanSpace ℝ (Fin n)) w with hcdef
  have hc : c ∈ atlas (EuclideanSpace ℝ (Fin n)) L.Limit := chart_mem_atlas _ w
  have hws : w ∈ c.source := mem_chart_source _ w
  have hcs : ContMDiffOn (𝓡 n) (𝓡 n) ∞ c.symm c.target :=
    contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc)
  set W := c.target ∩ c.symm ⁻¹' V with hW
  have hWo : IsOpen W := c.isOpen_inter_preimage_symm hVo
  have hcw : c w ∈ W := ⟨c.map_source hws, by rw [mem_preimage, c.left_inv hws]; exact hw⟩
  obtain ⟨ε', hε', hεW⟩ := Metric.isOpen_iff.mp hWo _ hcw
  set s : ℝ := ε' / 4 with hsdef
  have hs : 0 < s := by positivity
  have hsub : ∀ {b : ℝ}, b ≤ 2 * s → Metric.closedBall (c w) b ⊆ W := fun hb =>
    (Metric.closedBall_subset_closedBall hb).trans
      ((Metric.closedBall_subset_ball (by linarith)).trans hεW)
  have hsubT : ∀ {b : ℝ}, b ≤ 2 * s → Metric.closedBall (c w) b ⊆ c.target := fun hb =>
    (hsub hb).trans inter_subset_left
  -- the limit coefficients are bounded on `B̄(c w, s) × B̄(0, 1)²`
  set Ginf : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      ℝ := fun q => pullbackMetricCoefficients L.metric c.symm q.1 q.2.1 q.2.2 with hGinf
  have hB₀ : ContDiffOn ℝ ∞ (pullbackMetricCoefficients L.metric c.symm) c.target :=
    contDiffOn_pullback_metric_coefficients _ c.open_target hcs
  have hG : ContDiffOn ℝ ∞ Ginf (c.target ×ˢ univ) := by
    have h1 := (hB₀.comp contDiffOn_fst fun q hq => hq.1).clm_apply
      ((contDiff_fst.comp contDiff_snd).contDiffOn (s := c.target ×ˢ
        (univ : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))))
    exact h1.clm_apply ((contDiff_snd.comp contDiff_snd).contDiffOn (s := c.target ×ˢ
      (univ : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))))
  have hKc : IsCompact (Metric.closedBall (c w) s ×ˢ
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ×ˢ
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)) :=
    (isCompact_closedBall _ _).prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  obtain ⟨C, hC⟩ := hKc.exists_bound_of_continuousOn (hG.continuousOn.mono
    fun q hq => ⟨hsubT (b := s) (by linarith) hq.1, mem_univ _⟩)
  -- order `0` of the window convergence on `B̄(c w, s)`
  obtain ⟨η, hη, hconv⟩ := L.metric_converges c hc _ (hsubT (b := s) (by linarith))
    (isCompact_closedBall _ _)
  obtain ⟨k0, hk0⟩ := hconv 0 1 one_pos
  -- the compact image of `B̄(c w, 2s)`
  have hK2 : IsCompact (c.symm '' Metric.closedBall (c w) (2 * s)) :=
    (isCompact_closedBall _ _).image_of_continuousOn
      (hcs.continuousOn.mono (hsubT (b := 2 * s) le_rfl))
  set O := c.source ∩ c ⁻¹' Metric.ball (c w) s with hO
  refine ⟨O, c.isOpen_inter_preimage Metric.isOpen_ball, ⟨hws, Metric.mem_ball_self hs⟩,
    Real.sqrt (2 * (C + 1)) * s, ?_⟩
  filter_upwards [hξ.tendsto_atTop.eventually (L.exhausts _ hK2),
    hξ.tendsto_atTop.eventually (eventually_ge_atTop k0), hdrift 1 one_pos] with
    j hjD hjk hjd w' hw'
  set i := L.subsequence (ξ j) with hi
  set f : EuclideanSpace ℝ (Fin n) → (X i).data.M := L.chart (ξ j) ∘ c.symm with hf
  -- the time-`tᵢ` coefficients on unit vectors
  have hlow : ∀ z ∈ Metric.closedBall (c w) s, ∀ u : EuclideanSpace ℝ (Fin n), ‖u‖ = 1 →
      pullbackMetricCoefficients ((X i).data.S.base.metric (t i)) f z u u ≤ C + 1 := by
    intro z hz u hu
    have hmem : ((0, z, u, u) : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
        EuclideanSpace ℝ (Fin n)) ∈ Icc (-η) η ×ˢ (Metric.closedBall (c w) s ×ˢ
          (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1)) :=
      ⟨⟨by linarith, hη.le⟩, hz, by simp [hu], by simp [hu]⟩
    have h0 := hk0 (ξ j) hjk 0 le_rfl _ hmem
    simp only [mapDerivNorm, norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h0
    have h4 := (abs_le.mp h0).2
    have hRw : rowMetricCoord (X i).data.S.base.metric (t i) (L.chart (ξ j)) c (0, z, u, u) =
        pullbackMetricCoefficients ((X i).data.S.base.metric (t i + 0)) f z u u := rfl
    have hL : limitMetricCoord L.metric c (0, z, u, u) = Ginf (z, u, u) := rfl
    rw [hRw, hL, add_zero] at h4
    have h3 := hC (z, u, u) ⟨hz, by simp [hu], by simp [hu]⟩
    rw [Real.norm_eq_abs] at h3
    linarith [(abs_le.mp h3).2]
  -- the time-`Tᵢ` coefficients
  have hup : ∀ z ∈ Metric.closedBall (c w) s, ∀ v : EuclideanSpace ℝ (Fin n),
      pullbackMetricCoefficients ((X i).data.S.base.metric (X i).time) f z v v ≤
        2 * (C + 1) * ‖v‖ ^ 2 := by
    intro z hz v
    have hzV : c.symm z ∈ V := (hsub (b := s) (by linarith) hz).2
    have hd := (hjd (c.symm z) (subset_closure hzV)
      (mfderiv (𝓡 n) 𝓘(ℝ, E) f z v)).2
    have ht := weakBckwdsDev_bilin_le_of_unit
      (pullbackMetricCoefficients ((X i).data.S.base.metric (t i)) f z) (hlow z hz) v
    have e1 : pullbackMetricCoefficients ((X i).data.S.base.metric (X i).time) f z v v =
        ((X i).data.S.base.metric (X i).time).inner (L.chart (ξ j) (c.symm z))
          (mfderiv (𝓡 n) 𝓘(ℝ, E) f z v) (mfderiv (𝓡 n) 𝓘(ℝ, E) f z v) := rfl
    have e2 : pullbackMetricCoefficients ((X i).data.S.base.metric (t i)) f z v v =
        ((X i).data.S.base.metric (t i)).inner (L.chart (ξ j) (c.symm z))
          (mfderiv (𝓡 n) 𝓘(ℝ, E) f z v) (mfderiv (𝓡 n) 𝓘(ℝ, E) f z v) := rfl
    rw [e1]
    rw [e2] at ht
    have h11 : (1 : ℝ) + 1 = 2 := by norm_num
    rw [h11] at hd
    nlinarith
  -- smoothness on `B(c w, 2s)` and the segment
  have hΦ : ContMDiffOn (𝓡 n) 𝓘(ℝ, E) ∞ f (Metric.ball (c w) (2 * s)) :=
    (L.chart_smooth (ξ j)).comp (hcs.mono (Metric.ball_subset_closedBall.trans
      (hsubT (b := 2 * s) le_rfl))) fun z hz =>
        hjD ⟨z, Metric.ball_subset_closedBall hz, rfl⟩
  have hw'b : c w' ∈ Metric.ball (c w) s := hw'.2
  have hseg : segment ℝ (c w) (c w') ⊆ Metric.ball (c w) s :=
    (convex_ball _ _).segment_subset (Metric.mem_ball_self hs) hw'b
  have hC1 : 0 ≤ 2 * (C + 1) := by
    have h3 := hC (c w, 0, 0) ⟨Metric.mem_closedBall_self hs.le, by simp, by simp⟩
    linarith [norm_nonneg (Ginf (c w, 0, 0))]
  have hdist := RicciFlow.Analysis.Manifold.riemannianEDistOf_le_of_pullbackMetric_segment
    ((X i).data.S.base.metric (X i).time) Metric.isOpen_ball (hΦ.of_le (by norm_num))
    (hseg.trans (Metric.ball_subset_ball (by linarith))) hC1
    fun z hz => hup z (Metric.ball_subset_closedBall (hseg hz)) _
  have hfw : f (c w) = L.chart (ξ j) w := by
    simp only [hf, Function.comp_apply, c.left_inv hws]
  have hfw' : f (c w') = L.chart (ξ j) w' := by
    simp only [hf, Function.comp_apply, c.left_inv hw'.1]
  rw [hfw, hfw'] at hdist
  refine hdist.trans (ENNReal.ofReal_le_ofReal ?_)
  have hn' : ‖c w' - c w‖ ≤ s := by
    have := Metric.mem_ball.mp hw'b
    rw [dist_eq_norm] at this
    linarith
  exact mul_le_mul_of_nonneg_left hn' (Real.sqrt_nonneg _)

/-- **(3B) `WeakBckwdsDevEvolvedChartsStatement` over (B2) and (B5).** (B1), (B3), (B3a) and
(B3a-loc) are proved. -/
theorem weakBckwdsDevEvolvedCharts_of_finalSlice_transfer
    (h2 : WeakBckwdsDevFinalSliceConvergesStatement.{u} E)
    (h5 : WeakBckwdsDevChartTransferStatement.{u} E) :
    WeakBckwdsDevEvolvedChartsStatement.{u} E :=
  weakBckwdsDevEvolvedCharts_of_localDist h2 weakBckwdsDevEvolvedLocalDist h5

end RicciFlow.Bamler.Structure
