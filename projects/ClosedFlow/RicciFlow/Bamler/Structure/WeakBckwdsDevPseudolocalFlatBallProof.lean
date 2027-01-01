/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevStaticConeFarFlatSplit
import RicciFlow.Bamler.Structure.RicciFlowPointwiseMetricDriftProof
import RicciFlow.Pseudolocality.CurvatureVolume.LowDimension

/-! # (SC-P) over a chart-point initial-geometry child and a ball-capture child

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_weak_bckwds_pseudo`,
lines 7278–7283; Perelman 2002, 10.1 in the closed form
`RicciFlow.Pseudolocality.closed_pseudolocality` (initial scalar `≥ -r⁻²` and almost-Euclidean
isoperimetry on `B(p, r)`; conclusion `|Rm| ≤ a/t + (e r)⁻²` on `B_t(p, e r)`,
`t ∈ (0, (ε r)²]`, the duration `ε ≤ e` free).

Target: `WeakBckwdsDevPseudolocalFlatBallStatement` (SC-P,
`WeakBckwdsDevStaticConeFarFlatSplit.lean`). Route used here (no moving-ball bootstrap):

* the base slice is `b = T - 3 ≤ t₀`, the window `[b, T]` has length `3 = (ε r)²` with
  `ε = √3 / r ≤ e` (`ClosedUnitRicciSource.curvature_le_of_initialGeometry_three`, proved); for
  `s ∈ [t₀, T]`, `s - b ≥ 1`, so `|Rm|(g_s) ≤ a + (e r)⁻²`, made `≤ min(η, κ)` by `a` small and
  `r` large, at every point `Φ v`, `‖v‖ < 4ρ`, centred pseudolocality (no ball estimate used);
* **(P1)** `WeakBckwdsDevChartPointInitialGeometryStatement`: an `η₁`-controlled chart of
  `B(0, R₀)` with `|Rm| ≤ η₁` on its image gives `InitialGeometry r δ` at every `Φ v`,
  `‖v‖ + 3 r ≤ R₀`;
* **(P2)** `WeakBckwdsDevLaterChartBallCaptureStatement`: `κ`-control on `[T - 131, t₀]` and
  `|Rm| ≤ κ` on `Φ(B(0, 4ρ))` over `[t₀, T]` give `B_{s'}(z, ρ) ⊆ Φ(B(0, 2ρ))` for every
  `s' ∈ [T - 131, T]`;
* then `s ≤ t₀` is the chart hypothesis and `s ≥ t₀` the pseudolocality bound, at `w = Φ v`.

`dim E ≤ 1` is separate: `Rm ≡ 0` (`curvatureNorm_zero_of_finrank_le_one`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Geometry.ModelChange
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## Centred pseudolocality over a window of length three -/

/-- **Perelman's pseudolocality at a point, window `[b, b + 3]`.** The universal constants
`δ`, `e` (from `closed_pseudolocality`, coefficient `a`) come first; for `r ≥ 2 / e` the
duration `ε = √3 / r ≤ e` makes the window exactly `3`, so only `[b, b + 3]` must be regular,
while the spatial term stays `1 / (e r)²`. -/
theorem ClosedUnitRicciSource.curvature_le_of_initialGeometry_three
    (hn : 2 ≤ Module.finrank ℝ E) {a : ℝ} (ha : 0 < a) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ e : ℝ, 0 < e ∧ ∀ (X : ClosedUnitRicciSource.{u} E) (b r : ℝ),
      2 / e ≤ r → Icc b (b + 3) ⊆ X.domain.regular → ∀ y : X.data.M,
      RicciFlow.Pseudolocality.InitialGeometry (modelChangedMetric (X.data.S.base.metric b))
        (y : ModelChanged E X.data.M) r δ →
      ∀ t ∈ Icc (1 : ℝ) 3,
        RicciFlow.Pseudolocality.curvatureNorm (X.data.S.base.metric (b + t)) y ≤
          a / t + 1 / (e * r) ^ 2 := by
  obtain ⟨δ, e, hδ, -, he, -, hP⟩ :=
    RicciFlow.Pseudolocality.closed_pseudolocality.{u} (Module.finrank ℝ E) hn a ha
  refine ⟨δ, hδ, e, he, fun X b r hr hwin y hinit t ht => ?_⟩
  have hr0 : 0 < r := lt_of_lt_of_le (div_pos two_pos he) hr
  have h2er : 2 ≤ e * r := by
    rw [div_le_iff₀ he] at hr
    linarith
  have hs3 : Real.sqrt 3 ≤ 2 := by
    rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hε : 0 < Real.sqrt 3 / r := div_pos (Real.sqrt_pos.mpr (by norm_num)) hr0
  have hεr : (Real.sqrt 3 / r * r) ^ 2 = 3 := by
    rw [div_mul_cancel₀ _ hr0.ne', Real.sq_sqrt (by norm_num)]
  have hεe : Real.sqrt 3 / r ≤ e := by
    rw [div_le_iff₀ hr0]
    linarith
  have hS' := isSolutionOn_timeShift X.data.isSolution b
  have hJo : IsOpen ((fun σ : ℝ => σ + b) ⁻¹' X.domain.regular) :=
    X.domain.regular_isOpen.preimage (continuous_id.add continuous_const)
  have hflowE : RicciFlow.Geometry.Flow.IsRicciFlowOn
      (fun σ => X.data.S.base.metric (σ + b)) ((fun σ : ℝ => σ + b) ⁻¹' X.domain.regular) :=
    isRicciFlowOn_of_isOpen_subset_regular hS' hJo (fun σ hσ => hσ)
  have hpos : 0 < (Real.sqrt 3 / r * r) ^ 2 := by rw [hεr]; norm_num
  have hflowR : RicciFlow.Geometry.Flow.IsRicciFlowOn
      (fun σ => modelChangedMetric (X.data.S.base.metric (σ + b)))
      (Icc 0 ((Real.sqrt 3 / r * r) ^ 2)) :=
    isRicciFlowOn_modelChanged hpos
      (hflowE.mono (fun σ hσ => hwin ⟨by linarith [hσ.1], by linarith [hσ.2, hεr]⟩))
  have hinit' : RicciFlow.Pseudolocality.InitialGeometry
      ((fun σ => modelChangedMetric (X.data.S.base.metric (σ + b))) 0)
      (y : ModelChanged E X.data.M) r δ := by
    simpa only [zero_add] using hinit
  have hEst := hP (ModelChanged E X.data.M)
    (fun σ => modelChangedMetric (X.data.S.base.metric (σ + b))) y r (Real.sqrt 3 / r)
    hr0 hε hεe hflowR hinit'
  have hy : (y : ModelChanged E X.data.M) ∈ riemannianBallOf
      (modelChangedMetric (X.data.S.base.metric (t + b))) y (e * r) :=
    lt_of_eq_of_lt (riemannianEDistOf_self _ _) (ENNReal.ofReal_pos.mpr (mul_pos he hr0))
  have hbound := hEst t ⟨by linarith [ht.1], by rw [hεr]; exact ht.2⟩ y hy
  have hcn := curvatureNorm_modelChanged (X.data.S.base.metric (t + b))
    (y : ModelChanged E X.data.M)
  rw [add_comm b t, ← hcn]
  exact hbound

/-! ## The children -/

variable (E) in
/-- **Child (P1): a controlled chart gives `InitialGeometry` at its points** (the transfer
step `initialGeometryOfControlledChart`, recentred). If `2 ≤ dim E`, for `δ, r > 0` there is
`η₁ ∈ (0, 1/2]` such that for every row, regular time `s`, and chart `Φ : B(0, R₀) → M` which is
`η₁`-controlled for `g_s` with `|Rm|(g_s) ≤ η₁` on its image, every `Φ v` with `‖v‖ + 3r ≤ R₀`
satisfies `InitialGeometry (g_s) (Φ v) r δ`.

*Why true.* `Ψ u = Φ (v + u)` on `B(0, 3r) ⊆ B(-v, R₀)` is a chart centred at `Φ v` with the same
control (the translation has derivative the identity), and `|R| ≤ n² |Rm| ≤ n² η₁ ≤ 1/r²`
(`scalar_abs_le_rm`) for `η₁ ≤ 1/(n² r²)`; `initialGeometryOfControlledChart` at `δ` (taking
`η₁` at most its `η`) gives the conclusion.

*Refute note.* Flat `ℝⁿ`, `Φ = id`: Euclidean balls. The hypothesis `2 ≤ dim E` is the one of
`initialGeometryOfControlledChart`. Expected size: ~120-180 lines (the translated
`PartialDiffeomorph` and its `mfderiv`). -/
def WeakBckwdsDevChartPointInitialGeometryStatement : Prop :=
  2 ≤ Module.finrank ℝ E → ∀ δ : ℝ, 0 < δ → ∀ r : ℝ, 0 < r →
  ∃ η₁ : ℝ, 0 < η₁ ∧ η₁ ≤ 1 / 2 ∧
  ∀ (X : ClosedUnitRicciSource.{u} E) (s R₀ : ℝ), s ∈ X.domain.regular →
  ∀ Φ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
      (𝓡 (Module.finrank ℝ E)) (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
      (ModelChanged E X.data.M) ∞,
    Φ.source = Metric.ball 0 R₀ → WideSlabChartControlled X s η₁ Φ →
    (∀ v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) R₀,
      weakBckwdsDevRmNorm X s (Φ v) ≤ η₁) →
    ∀ v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)), ‖v‖ + 3 * r ≤ R₀ →
      RicciFlow.Pseudolocality.InitialGeometry (modelChangedMetric (X.data.S.base.metric s))
        (Φ v) r δ

variable (E) in
/-- **Child (P2): capture of the `ρ`-balls of all times in the chart image.** For `ρ > 0`
there is `κ ∈ (0, 1/2]` such that for every row regular on `[T - 131, T]`, `t₀ ∈ [T - 2, T - 1]`
and chart `Φ : B(0, R₀) → M`, `R₀ ≥ 4ρ`, `Φ 0 = z`, which is `κ`-controlled for every `g_s`,
`s ∈ [T - 131, t₀]`, and has `|Rm|(g_τ) ≤ κ` on `Φ(B(0, 4ρ))` for `τ ∈ [t₀, T]`: every `w` with
`d_{s'}(z, w) < ρ`, `s' ∈ [T - 131, T]`, is `Φ v` for some `‖v‖ < 2ρ`.

*Why true.* For `s' ≤ t₀`, `Φ^* g_{s'} ≥ (1 - κ)² δ ≥ δ/4` on `B(0, R₀) ⊇ B̄(0, 2ρ)`, and
`riemannianBallOf_subset_image_ball_of_buffered` (`λ = 1/2`, `L = 2ρ`) gives
`B_{s'}(z, ρ) ⊆ Φ(B(0, 2ρ))`. For `s' ∈ (t₀, T]` (`s' - t₀ ≤ 2`, regular),
`ricciFlowPointwiseMetricDrift` at each `Φ v`, `v ∈ B̄(0, 2ρ)`, gives
`g_{s'} ≥ (1 - λ) g_{t₀}` there, so `Φ^* g_{s'} ≥ (1 - λ)(1 - κ)² δ ≥ δ/4` for `λ, κ ≤ 1/4`;
the same buffered lemma applies. The row is compact and connected, so `d_{s'}` is finite.

*Refute note.* Flat `ℝⁿ`, `Φ = z + id`: `B_{s'}(z, ρ) = Φ(B(0, ρ))`. Expected size: ~120-160
lines (mostly the buffered-lemma setup of `initialGeometryOfControlledChart`). -/
def WeakBckwdsDevLaterChartBallCaptureStatement : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 / 2 ∧
  ∀ X : ClosedUnitRicciSource.{u} E, Icc (X.time - 131) X.time ⊆ X.domain.regular →
  ∀ t₀ ∈ Icc (X.time - 2) (X.time - 1), ∀ (z : X.data.M) (R₀ : ℝ),
  ∀ Φ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
      (𝓡 (Module.finrank ℝ E)) (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
      (ModelChanged E X.data.M) ∞,
    Φ.source = Metric.ball 0 R₀ → 4 * ρ ≤ R₀ → Φ 0 = (z : ModelChanged E X.data.M) →
    (∀ s ∈ Icc (X.time - 131) t₀, WideSlabChartControlled X s κ Φ) →
    (∀ τ ∈ Icc t₀ X.time,
      ∀ v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) (4 * ρ),
        weakBckwdsDevRmNorm X τ (Φ v) ≤ κ) →
    ∀ s' ∈ Icc (X.time - 131) X.time, ∀ w : X.data.M, weakBckwdsDevDist X s' z w < ρ →
      ∃ v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) (2 * ρ),
        Φ v = (w : ModelChanged E X.data.M)

/-! ## The closer -/

/-- **(SC-P) from (P1) and (P2).** `m = min(η, κ)`, `a = m/2`, `r = 2 (1 + 1/m) / e`,
`r₀ = 4ρ + 3r`, `η₀ = min(m, η₁)`; base slice `T - 3`. -/
theorem weakBckwdsDevPseudolocalFlatBall_of_children
    (hP1 : WeakBckwdsDevChartPointInitialGeometryStatement.{u} E)
    (hP2 : WeakBckwdsDevLaterChartBallCaptureStatement.{u} E) :
    WeakBckwdsDevPseudolocalFlatBallStatement.{u} E := by
  intro η hη ρ hρ
  by_cases hdim : Module.finrank ℝ E ≤ 1
  · refine ⟨1, 1, one_pos, one_pos, fun X _ t₀ _ z Φ _ _ _ s _ s' _ w _ => ?_⟩
    have h := weakBckwdsDevRmNorm_eq_curvatureNorm X s w
    rw [RicciFlow.Pseudolocality.curvatureNorm_zero_of_finrank_le_one _ hdim] at h
    exact h.le.trans hη.le
  have hn : 2 ≤ Module.finrank ℝ E := by omega
  obtain ⟨κ, hκ, hκ2, hcap⟩ := hP2 ρ hρ
  have hm0 : 0 < min η κ := lt_min hη hκ
  have hmη : min η κ ≤ η := min_le_left _ _
  have hmκ : min η κ ≤ κ := min_le_right _ _
  obtain ⟨δ, hδ, e, he, hPL⟩ :=
    ClosedUnitRicciSource.curvature_le_of_initialGeometry_three (E := E) hn
      (a := min η κ / 2) (by linarith)
  obtain ⟨r, hr0, hr2, hcoef⟩ : ∃ r : ℝ, 0 < r ∧ 2 / e ≤ r ∧
      1 / (e * r) ^ 2 ≤ min η κ / 2 := by
    have hq0 : 0 < 1 / min η κ := by positivity
    have hq : min η κ * (1 / min η κ) = 1 := mul_one_div_cancel hm0.ne'
    refine ⟨2 * (1 + 1 / min η κ) / e, by positivity,
      div_le_div_of_nonneg_right (by linarith) he.le, ?_⟩
    have her : e * (2 * (1 + 1 / min η κ) / e) = 2 * (1 + 1 / min η κ) := by field_simp
    rw [her, div_le_div_iff₀ (by positivity) (by norm_num)]
    have hx : min η κ * (2 * (1 + 1 / min η κ)) ^ 2 =
        4 * (min η κ + 2 * (min η κ * (1 / min η κ)) +
          (min η κ * (1 / min η κ)) * (1 / min η κ)) := by ring
    rw [hx, hq]
    linarith
  obtain ⟨η₁, hη₁, hη₁2, hIG⟩ := hP1 hn δ hδ r hr0
  have hm1 : 0 < min (min η κ) η₁ := lt_min hm0 hη₁
  have hη₀m : min (min η κ) η₁ ≤ min η κ := min_le_left _ _
  have hη₀1 : min (min η κ) η₁ ≤ η₁ := min_le_right _ _
  refine ⟨4 * ρ + 3 * r, min (min η κ) η₁, by linarith, hm1, ?_⟩
  intro X hreg t₀ ht₀ z Φ hsrc h0 hctl s hs s' hs' w hw
  have hb : X.time - 3 ∈ Icc (X.time - 131) t₀ := ⟨by linarith, by linarith [ht₀.1]⟩
  have hbreg : Icc (X.time - 3) (X.time - 3 + 3) ⊆ X.domain.regular := fun σ hσ =>
    hreg ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
  have hIGv : ∀ v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) (4 * ρ),
      RicciFlow.Pseudolocality.InitialGeometry
        (modelChangedMetric (X.data.S.base.metric (X.time - 3))) (Φ v) r δ := by
    intro v hv
    refine hIG X (X.time - 3) (4 * ρ + 3 * r) (hreg ⟨by linarith, by linarith⟩) Φ hsrc
      ((hctl _ hb).1.mono hm1.le hη₀1 (by linarith))
      (fun v' hv' => ((hctl _ hb).2 v' hv').trans hη₀1) v ?_
    rw [mem_ball_zero_iff] at hv
    linarith
  have hcurv : ∀ τ ∈ Icc t₀ X.time,
      ∀ v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) (4 * ρ),
        weakBckwdsDevRmNorm X τ (Φ v) ≤ min η κ := by
    intro τ hτ v hv
    have h1 := hPL X (X.time - 3) r hr2 hbreg (Φ v) (hIGv v hv) (τ - (X.time - 3))
      ⟨by linarith [ht₀.1, hτ.1], by linarith [hτ.2]⟩
    rw [show X.time - 3 + (τ - (X.time - 3)) = τ by ring] at h1
    have h2 : min η κ / 2 / (τ - (X.time - 3)) ≤ min η κ / 2 :=
      div_le_self (by linarith) (by linarith [ht₀.1, hτ.1])
    exact le_trans (le_of_eq (weakBckwdsDevRmNorm_eq_curvatureNorm X τ (Φ v)))
      (h1.trans (by linarith))
  obtain ⟨v, hv, hvw⟩ := hcap X hreg t₀ ht₀ z (4 * ρ + 3 * r) Φ hsrc (by linarith) h0
    (fun σ hσ => (hctl σ hσ).1.mono hm1.le (hη₀m.trans hmκ) (by linarith))
    (fun τ hτ v hv => (hcurv τ hτ v hv).trans hmκ) s' hs' w hw
  have hv4 : v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) (4 * ρ) :=
    Metric.ball_subset_ball (by linarith) hv
  have hv0 : v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
      (4 * ρ + 3 * r) := Metric.ball_subset_ball (by linarith) hv
  change weakBckwdsDevRmNorm X s w ≤ η
  subst hvw
  rcases le_or_gt s t₀ with hst | hst
  · exact ((hctl s ⟨hs.1, hst⟩).2 v hv0).trans (hη₀m.trans hmη)
  · exact (hcurv s ⟨hst.le, hs.2⟩ v hv4).trans hmη

end RicciFlow.Bamler.Structure
