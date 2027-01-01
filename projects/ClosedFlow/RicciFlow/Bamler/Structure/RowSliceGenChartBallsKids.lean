/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RowSliceGenChartsProof
import RicciFlow.Geometry.ChartBallCaptureProof

/-! # The charts of a dimension-`n` core cover a fixed row ball

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, l.4552–4561 (the `ψ_i` are
diffeomorphisms onto open sets with `ψ_i^* g^i → g` in `C^∞_loc`).

`rowSliceCoreChartBallsStatementGen'_of_radius` proves `RowSliceCoreChartBallsStatementGen'`
(`RowSliceGenChartsProof.lean`) over one named child, the curvature-radius floor
`RowSliceCoreChartRadiusStatementGen'`.

**Proved here (the ball capture).** `RowSliceCoreGen.eventually_ball_subset_image`: for every
dimension-`n` chart core `P`, every `z` and every `N ∈ 𝓝 z` there is `r > 0` such that for
large `i` every row point within row distance `r` of `P.chart i z` at the slice time is the
chart image of a point of `N` in the domain. Take the chart `c` at `z` and a closed coordinate
ball `B̄(c z, 3s)` mapped by `c.symm` into `interior N`; the limit coefficients are `≥ μ` on
`B̄(c z, s)` (`exists_pullback_coeff_lower_gen`); by `exhausts` the image of `B̄(c z, 2s)` is
eventually in the domain, and by `metric_converges` at order `0` and `σ = 0` the coefficients
of `(chart i ∘ c.symm)^* g_i(t_i)` are eventually `≥ μ / 2` on `B̄(c z, s)`. The Hausdorff
capture `RicciFlow.Geometry.chartBallCapture'` then covers the row ball of radius
`√(μ / 2) s`.

The generic helpers `exists_pullback_coeff_lower_gen` and `le_bilin_of_unit_gen` are the
dimension-`n` copies of `exists_pullback_coeff_lower` and `le_bilin_of_unit`
(`CentredShiChildrenProof.lean`, not imported here).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open scoped Manifold ContDiff Topology ENNReal
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## Generic helpers -/

/-- The coordinate coefficients of a metric in an atlas chart of an `n`-manifold have a
positive lower bound on unit vectors over a closed ball inside the chart target. -/
theorem exists_pullback_coeff_lower_gen {n : ℕ} {Limit : Type*} [TopologicalSpace Limit]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) Limit] [IsManifold (𝓡 n) ∞ Limit]
    (metric : SmoothRiemannianMetric (𝓡 n) Limit)
    {c : OpenPartialHomeomorph Limit (EuclideanSpace ℝ (Fin n))}
    (hc : c ∈ atlas (EuclideanSpace ℝ (Fin n)) Limit) {z₀ : EuclideanSpace ℝ (Fin n)} {R : ℝ}
    (hR : 0 ≤ R) (hball : Metric.closedBall z₀ R ⊆ c.target) (hn : 0 < n) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ z ∈ Metric.closedBall z₀ R, ∀ v : EuclideanSpace ℝ (Fin n),
      ‖v‖ = 1 → μ ≤ pullbackMetricCoefficients metric c.symm z v v := by
  have hcs : ContMDiffOn (𝓡 n) (𝓡 n) ∞ c.symm c.target :=
    contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc)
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
  have hmd : c.MDifferentiable (𝓡 n) (𝓡 n) := mdifferentiable_of_mem_atlas hc
  have hGpos : ∀ z ∈ c.target, ∀ v, v ≠ 0 → 0 < Ginf (z, v, v) := by
    intro z hz v hv
    have hbij := hmd.symm.mfderiv_bijective (x := z) (by rwa [c.symm_source])
    exact pullbackMetricCoefficients_pos metric hbij.1 hv
  have _ : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; exact hn)
  have hPc : IsCompact (Metric.closedBall z₀ R ×ˢ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    (isCompact_closedBall _ _).prod (isCompact_sphere _ _)
  have hPne : (Metric.closedBall z₀ R ×ˢ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1).Nonempty :=
    (Metric.nonempty_closedBall.mpr hR).prod (NormedSpace.sphere_nonempty.mpr zero_le_one)
  have hfc : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
      Ginf (p.1, p.2, p.2)) (Metric.closedBall z₀ R ×ˢ
        Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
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
theorem le_bilin_of_unit_gen {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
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

/-! ## The ball capture for a core -/

/-- **The charts of a dimension-`n` core eventually cover a fixed row ball inside the image of
a neighbourhood.** See the module docstring. -/
theorem RowSliceCoreGen.eventually_ball_subset_image {n : ℕ} [NeZero (Module.finrank ℝ E)]
    (hdim : Module.finrank ℝ E = n) {X : ℕ → ClosedUnitRicciSource.{u} E}
    {h : ∀ i, (X i).HasRegularKernelSlab} {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (rowSlabFamily X h φ R o).flow)
      (Iic (0 : ℝ))} {t : ℕ → ℝ} {a : ℝ} (P : RowSliceCoreGen n X h φ R C t a)
    (z : P.Limit) {N : Set P.Limit} (hN : N ∈ 𝓝 z) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ i in atTop, ∀ q : (X (φ (P.κ i))).data.M,
      riemannianEDistOf ((X (φ (P.κ i))).data.S.base.metric (t (φ (P.κ i))))
        (P.chart i z) q < ENNReal.ofReal r →
      ∃ w ∈ N, w ∈ P.domain i ∧ P.chart i w = q := by
  have hn : 0 < n := hdim ▸ Nat.pos_of_ne_zero (NeZero.ne (Module.finrank ℝ E))
  set c := chartAt (EuclideanSpace ℝ (Fin n)) z
  have hc : c ∈ atlas (EuclideanSpace ℝ (Fin n)) P.Limit := chart_mem_atlas _ z
  have hzs : z ∈ c.source := mem_chart_source _ z
  have hcs : ContMDiffOn (𝓡 n) (𝓡 n) ∞ c.symm c.target :=
    contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc)
  -- a coordinate ball mapped into `interior N`
  set V := c.target ∩ c.symm ⁻¹' interior N
  have hVo : IsOpen V := c.isOpen_inter_preimage_symm isOpen_interior
  have hzV : c z ∈ V := ⟨c.map_source hzs, by
    rw [mem_preimage, c.left_inv hzs]
    exact mem_interior_iff_mem_nhds.2 hN⟩
  obtain ⟨ε, hε, hεV⟩ := Metric.isOpen_iff.mp hVo _ hzV
  set s : ℝ := ε / 4 with hsdef
  have hs : 0 < s := by linarith
  have hsub : ∀ {b : ℝ}, b ≤ 3 * s → Metric.closedBall (c z) b ⊆ V := fun hb =>
    (Metric.closedBall_subset_closedBall hb).trans
      ((Metric.closedBall_subset_ball (by linarith)).trans hεV)
  have hsubT : ∀ {b : ℝ}, b ≤ 3 * s → Metric.closedBall (c z) b ⊆ c.target := fun hb =>
    (hsub hb).trans inter_subset_left
  -- the lower bound of the limit coefficients
  obtain ⟨μ, hμ, hμle⟩ := exists_pullback_coeff_lower_gen P.metric hc hs.le
    (hsubT (b := s) (by linarith)) hn
  -- the metric convergence on `B̄(c z, s)` at order `0`
  obtain ⟨η, hη, hconv⟩ := P.metric_converges c hc _ (hsubT (b := s) (by linarith))
    (isCompact_closedBall _ _)
  obtain ⟨k0, hk0⟩ := hconv 0 (μ / 2) (half_pos hμ)
  -- the compact image of `B̄(c z, 2s)`
  have hK2 : IsCompact (c.symm '' Metric.closedBall (c z) (2 * s)) :=
    (isCompact_closedBall _ _).image_of_continuousOn
      (hcs.continuousOn.mono (hsubT (b := 2 * s) (by linarith)))
  have hsq : 0 < Real.sqrt (μ / 2) := Real.sqrt_pos.2 (half_pos hμ)
  refine ⟨Real.sqrt (μ / 2) * s, by positivity, ?_⟩
  filter_upwards [P.exhausts _ hK2, eventually_ge_atTop k0] with i hiD hik
  intro q hq
  -- the lower bound of the row coefficients
  have hlow : ∀ y ∈ Metric.closedBall (c z) s, ∀ v, μ / 2 * ‖v‖ ^ 2 ≤
      pullbackMetricCoefficients ((X (φ (P.κ i))).data.S.base.metric (t (φ (P.κ i))))
        (P.chart i ∘ c.symm) y v v := by
    intro y hy
    refine le_bilin_of_unit_gen _ fun u hu => ?_
    have hmem : ((0, y, u, u) : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
        EuclideanSpace ℝ (Fin n)) ∈ Icc (-η) η ×ˢ (Metric.closedBall (c z) s ×ˢ
          (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1)) :=
      ⟨⟨by linarith, hη.le⟩, hy, by simp [hu], by simp [hu]⟩
    have h0 := hk0 i hik 0 le_rfl _ hmem
    simp only [mapDerivNorm, norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h0
    have h4 := (abs_le.mp h0).1
    have hRw : rowMetricCoord (X (φ (P.κ i))).data.S.base.metric (t (φ (P.κ i)))
        (P.chart i) c (0, y, u, u) =
        pullbackMetricCoefficients ((X (φ (P.κ i))).data.S.base.metric (t (φ (P.κ i)) + 0))
          (P.chart i ∘ c.symm) y u u := rfl
    have hL : limitMetricCoord P.metric c (0, y, u, u) =
        pullbackMetricCoefficients P.metric c.symm y u u := rfl
    rw [hRw, hL, add_zero] at h4
    have h3 := hμle y hy u hu
    linarith
  -- the capture
  have hΦ : ContMDiffOn (𝓡 n) 𝓘(ℝ, E) ∞ (P.chart i ∘ c.symm)
      (Metric.ball (c z) (2 * s)) :=
    (P.chart_smooth i).comp (hcs.mono (Metric.ball_subset_closedBall.trans
      (hsubT (b := 2 * s) (by linarith)))) fun y hy =>
        hiD ⟨y, Metric.ball_subset_closedBall hy, rfl⟩
  have hball : Metric.closedBall (c z) s ⊆ Metric.ball (c z) (2 * s) :=
    Metric.closedBall_subset_ball (by linarith)
  have hΦz : (P.chart i ∘ c.symm) (c z) = P.chart i z := by
    simp only [Function.comp_apply, c.left_inv hzs]
  rw [← hΦz] at hq
  obtain ⟨y, hy, hyq⟩ := RicciFlow.Geometry.chartBallCapture'.{u} E n (X (φ (P.κ i))).data.M
    ((X (φ (P.κ i))).data.S.base.metric (t (φ (P.κ i)))) (P.chart i ∘ c.symm)
    (Metric.ball (c z) (2 * s)) (c z) s (μ / 2) hdim.symm Metric.isOpen_ball hΦ
    (half_pos hμ) hball hlow q hq
  have hyV : y ∈ V := hsub (b := s) (by linarith) hy
  refine ⟨c.symm y, interior_subset hyV.2, hiD ⟨y, ?_, rfl⟩, hyq⟩
  exact Metric.closedBall_subset_closedBall (by linarith) hy

/-! ## The curvature-radius child and the parent -/

/-- **Child (curvature-radius floor at the chart images), dimension `n`.** In the setting of
`RowSliceCoreChartBallsStatementGen'`, for every chart core `P` and every `z` there is
`ρ' > 0` such that, for large `i`, the chart image `P.chart i z` has curvature radius `≥ ρ'`
at the slice time `t (φ (P.κ i))`.

Source: Bamler III, `RF-30-arxiv-2.tex`, l.4552–4561 (`ψ_i^* g^i → g` in `C^∞_loc`). Why it
is true for every core `P` (only its fields are used): take the atlas chart `c` at `z` and a
closed coordinate ball `B̄ ⊆ c.target` about `c z`; `metric_converges` at order `2` on
`[-η, η] × B̄` makes the coefficients of `(P.chart i ∘ c.symm)^* g_i(t_i + τ)`, `|τ| ≤ η`,
`C²`-close to the static limit coefficients, whose curvature is bounded on `B̄`. Curvature
moves little under `C²`-small perturbations (`sqrt_normSq_metricRm04At_le_of_metricDerivNorm_le`)
and is natural under the local diffeomorphisms `P.chart i ∘ c.symm`
(`curvDerivNorm_localPullMetric`), so `|Rm_{g_i(t_i + τ)}| ≤ A` on the image of `B̄`. By
`RowSliceCoreGen.eventually_ball_subset_image` the row ball `B_{t_i}(P.chart i z, r)` lies in
that image for large `i`. Hence `ρ' := min r (min (√η) (A + 1)^{-1/2})` is an admissible
parabolic radius. -/
def RowSliceCoreChartRadiusStatementGen' (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n k Δ : ℕ) : Prop :=
  ∀ hdim : Module.finrank ℝ E = n, ∀ hn : 0 < n, WorkingAssumptionStatement.{u} E Δ →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ) (hrows : SplitStaticRows k A X δ y),
  (∀ i, (X i).time = 0) →
  (∀ i, IsAlmostSelfsimilar (X i).data.S (X i).kernel (X i).time (δ i) 1
    (X i).data.basepoint) →
  letI : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  ∀ φ : ℕ → ℕ, StrictMono φ → ∀ R : MetricFlowPair.{u} (Iic (0 : ℝ)), R.times = Iic 0 →
    R.flow.IsFutureContinuous →
    (∀ J ⊆ Iic (0 : ℝ),
      R.CompactnessBounds J (bamlerHn (Module.finrank ℝ E)) 0 (fun _ => 1) 1) →
    R.HasSingletonSlice 0 →
  ∀ C : MetricFlow.Correspondence.{u, u}
      (fun o => (rowSlabFamily X hrows.hasRegularKernelSlab φ R o).flow) (Iic (0 : ℝ)),
    (∀ s, CompleteSpace (C.Space s)) → (∀ s, TopologicalSpace.SeparableSpace (C.Space s)) →
    ConvergesWithinOnCompacts (rowSlabFamily X hrows.hasRegularKernelSlab φ R) C ∅ →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ a : ℝ, a ∈ Icc (1 : ℝ) 2 → Tendsto (fun i => (X i).time - t i) atTop (𝓝 a) →
  ∀ P : RowSliceCoreGen n X hrows.hasRegularKernelSlab φ R C t a,
  ∀ z : P.Limit, ∃ ρ' : ℝ, 0 < ρ' ∧ ∀ᶠ i in atTop,
    ENNReal.ofReal ρ' ≤
      curvatureRadius (X (φ (P.κ i))).data.S (P.chart i z) (t (φ (P.κ i)))

/-- **The charts of a core cover a fixed row ball, over the curvature-radius child.** The
ball capture is `RowSliceCoreGen.eventually_ball_subset_image`; the curvature-radius floor
is the child. -/
theorem rowSliceCoreChartBallsStatementGen'_of_radius {n k Δ : ℕ}
    (hrad : RowSliceCoreChartRadiusStatementGen'.{u} E n k Δ) :
    RowSliceCoreChartBallsStatementGen'.{u} E n k Δ := by
  intro hdim hn hWA A X δ y hrows htime hself φ hφ R hR hfc hRb hR0 C hCc hCs hconv t hage a
    ha hA P z N hN
  let _ : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  obtain ⟨r, hr, hcap⟩ := P.eventually_ball_subset_image hdim z hN
  obtain ⟨ρ', hρ', hev⟩ := hrad hdim hn hWA A X δ y hrows htime hself φ hφ R hR hfc hRb hR0 C
    hCc hCs hconv t hage a ha hA P z
  exact ⟨r, hr, ρ', hρ', hev.and hcap⟩

end RicciFlow.Bamler.Structure
