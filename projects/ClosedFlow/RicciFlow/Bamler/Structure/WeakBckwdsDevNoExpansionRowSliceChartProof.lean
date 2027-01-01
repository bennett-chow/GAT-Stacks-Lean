/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevNoExpansionCurvBallSliceChartProof
import RicciFlow.Bamler.Structure.WeakBckwdsDevStaticConeFarPointSplit
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Noncollapsing.ForwardTransfer

/-! # (SC-R) of `Cl_x_pp_no_expansion`: slice charts of one closed flow under a curvature bound

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Claim `Cl_x_pp_no_expansion`,
lines 7280–7288. The frozen target is `WeakBckwdsDevNoExpansionRowSliceChartStatement` (SC-R,
`WeakBckwdsDevNoExpansionCurvBallSliceChartProof.lean`): one closed Ricci flow, no limits.

It is proved here (`weakBckwdsDevNoExpansionRowSliceChart`) through one generic child, also
proved here:

* **(R-D)** `WeakBckwdsDevRowBallDistortionStatement` (`weakBckwdsDevRowBallDistortion`): if
  `|Rm| ≤ κ` over the slab between two times `a, b` (`|b - a| ≤ 2`) on the ball `B_a(p, r)`,
  then `d_a(p, q) < r` gives `d_b(p, q) < 2r` (`ricciFlowPointwiseMetricDrift` at `λ = 1/2`
  and `riemannianBallOf_subset_of_inner_le_mul` at `Q = 2`).

The glue `weakBckwdsDevNoExpansionRowSliceChart_of_children` takes `C = max C₀ 0`,
`ρ₁ = 8C + 60`, `η₁ = min η (1/10)`, `r₁ = 20C + 103`, `r₀ = 1/2`, `ρ = 1` and `κ` from (R-D):

1. `d_T(z₁, x') < 2C + 2`, `d_σ(z₁, z) < 4C + 24`, `d_{t₀}(z₁, q) < 8C + 50` (three uses of
   (R-D) about `z₁`, each ball inside `B(z₁, ρ₁)`), so `d_{t₀}(z₂, q) < K := 10C + 50`;
2. chart containment (as in `wideSlabChartRecentre`): the lower bound of `Φ^* g_{t₀}` on
   `B̄(0, 2K + 1)` and `riemannianBallOf_subset_image_ball_of_buffered` give `q = Φ c`,
   `‖c‖ < 2K + 1`; `Ψ v = Φ (v + c)` on `B(0, 3r)` (`wideSlabRecentredChart`) is
   `η₁`-, hence `η`-controlled for `g_{t₀}`;
3. image: `d_{t₀}(q, Ψ v) < 2` (`weakBckwdsDevDist_lt_of_chartControlled`), so (R-D) gives
   `d_T(q, Ψ v) < 4`; (R-D) at `z` gives `d_T(z, q) < 4`; hence `d_T(x', Ψ v) < 18 < 20`.

Guard: no SC / FX / WC / PW / K′ / D / K1 / `Lem_weak_bckwds_pseudo` lemma, no `CurvBall`;
the only imported results used are hypothesis-free (`wideSlabRecentredChart*`,
`weakBckwdsDevDist_lt_of_chartControlled`, `riemannianBallOf_subset_image_ball_of_buffered`,
`ricciFlowPointwiseMetricDrift`, `riemannianBallOf_subset_of_inner_le_mul`).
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

/-! ## The child -/

variable (E) in
/-- **Child (R-D): local distance distortion under a curvature bound** (generic; one closed flow,
`∂ₛ g = -2 Ric`). There is `κ > 0` such that for every row `X`, times `a, b` with `|b - a| ≤ 2`
and the slab between them regular, points `p, q` and `r`: if `|Rm|(g_s) ≤ κ` on `B_a(p, r)` for
every `s` between `a` and `b`, then `d_a(p, q) < r` implies `d_b(p, q) < 2r`.

*Why true.* `κ` from `ricciFlowPointwiseMetricDrift` at `λ = 1/2`: on `U = B_a(p, r)` (open)
`g_b ≤ (3/2) g_a` if `a ≤ b` and `(1/2) g_b ≤ g_a` if `b < a`, so `g_b ≤ 2 g_a` on `U`
(for the model-changed metrics; distances agree by `modelChangedMetric_edist`). Then
`d_b(p, q) ≤ d_{g_b|U}(p, q)` (`riemannianEDistOf_le_restrictOpen`)
`≤ √2 d_{g_a|U}(p, q)` (`riemannianEDistOf_le_of_inner_le_S50` for the restricted metrics)
`< √2 r` (`riemannianEDistOf_restrictOpen_lt_of_riemannianBallOf_subset`, `B_a(p, r) ⊆ U`).

*Refute note.* Static flows: `d_b = d_a`. The slab length bound makes `κ` row-independent; the
curvature hypothesis covers every time of the slab at every point of the time-`a` ball, which is
where an `a`-almost-minimizing curve from `p` to `q` lies. *Size.* 60–100 lines. -/
def WeakBckwdsDevRowBallDistortionStatement : Prop :=
  ∃ κ : ℝ, 0 < κ ∧ ∀ (X : ClosedUnitRicciSource.{u} E) (a b : ℝ), |b - a| ≤ 2 →
    Icc (min a b) (max a b) ⊆ X.domain.regular → ∀ (p q : X.data.M) (r : ℝ),
    (∀ s ∈ Icc (min a b) (max a b), ∀ w : X.data.M, weakBckwdsDevDist X a p w < r →
      weakBckwdsDevRmNorm X s w ≤ κ) →
    weakBckwdsDevDist X a p q < r → weakBckwdsDevDist X b p q < 2 * r

/-! ## Distances of a row -/

theorem weakBckwdsDevDist_triangle (X : ClosedUnitRicciSource.{u} E) (s : ℝ)
    (a b c : X.data.M) :
    weakBckwdsDevDist X s a c ≤ weakBckwdsDevDist X s a b + weakBckwdsDevDist X s b c :=
  ENNReal.toReal_le_add (DifferentialGeometry.riemannianEDistOf_triangle _ _ _ _)
    (DifferentialGeometry.riemannianEDistOf_ne_top _ _ _)
    (DifferentialGeometry.riemannianEDistOf_ne_top _ _ _)

theorem weakBckwdsDevDist_comm (X : ClosedUnitRicciSource.{u} E) (s : ℝ) (a b : X.data.M) :
    weakBckwdsDevDist X s a b = weakBckwdsDevDist X s b a := by
  unfold weakBckwdsDevDist
  rw [DifferentialGeometry.riemannianEDistOf_comm]

/-- **Chart containment** (the argument of `wideSlabChartRecentre`): if `Φ : B(0, ρ) → M` is
`η`-controlled for `g_s` with `η ≤ 1/2`, `Φ 0 = z`, `2K + 1 < ρ` and `d_s(z, q) < K`, then
`q = Φ c` with `‖c‖ < 2K + 1` (`riemannianBallOf_subset_image_ball_of_buffered`). -/
theorem weakBckwdsDevChart_mem_image_of_dist_lt (X : ClosedUnitRicciSource.{u} E) (s : ℝ)
    {η K ρ : ℝ} (hη : η ≤ 1 / 2)
    (Φ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
      (𝓡 (Module.finrank ℝ E)) (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
      (ModelChanged E X.data.M) ∞)
    (hsrc : Φ.source = Metric.ball 0 ρ) (hρ : 2 * K + 1 < ρ)
    (hctl : WideSlabChartControlled X s η Φ) {z q : X.data.M}
    (h0 : Φ 0 = (z : ModelChanged E X.data.M)) (hzq : weakBckwdsDevDist X s z q < K) :
    ∃ c ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) (2 * K + 1),
      Φ c = (q : ModelChanged E X.data.M) := by
  have hK0 : 0 ≤ K := le_trans ENNReal.toReal_nonneg hzq.le
  have hL : (0 : ℝ) ≤ 2 * K + 1 := by linarith
  have hcpt : IsCompact (riemannianClosedBallOf
      (DifferentialGeometry.euclideanMetric
        (E := EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))) 0 (2 * K + 1)) := by
    rw [riemannianClosedBallOf_euclideanMetric' _ hL]
    exact isCompact_closedBall _ _
  have hsrcL : riemannianClosedBallOf
      (DifferentialGeometry.euclideanMetric
        (E := EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))) 0 (2 * K + 1) ⊆ Φ.source := by
    rw [riemannianClosedBallOf_euclideanMetric' _ hL, hsrc]
    exact Metric.closedBall_subset_ball hρ
  have hlower : ∀ y ∈ riemannianClosedBallOf
      (DifferentialGeometry.euclideanMetric
        (E := EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))) 0 (2 * K + 1),
      ∀ v : TangentSpace (𝓡 (Module.finrank ℝ E)) y,
      (1 - η) ^ 2 * (DifferentialGeometry.euclideanMetric
          (E := EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).inner y v v ≤
        (modelChangedMetric (X.data.S.base.metric s)).inner (Φ y)
          (mfderiv (𝓡 (Module.finrank ℝ E)) (𝓡 (Module.finrank ℝ E)) Φ y v)
          (mfderiv (𝓡 (Module.finrank ℝ E)) (𝓡 (Module.finrank ℝ E)) Φ y v) := by
    intro y hy v
    have h := (hctl y (hsrcL hy) v).1
    have hv : (DifferentialGeometry.euclideanMetric
        (E := EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).inner y v v =
        @norm (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) _ v ^ 2 :=
      real_inner_self_eq_norm_sq (show EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) from v)
    rw [hv]
    exact h
  have hb := DifferentialGeometry.riemannianBallOf_subset_image_ball_of_buffered
    (DifferentialGeometry.euclideanMetric (E := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))))
    (modelChangedMetric (X.data.S.base.metric s)) Φ 0 (L := 2 * K + 1) (lam := η)
    (by linarith) hcpt hsrcL hlower
  have hfin : riemannianEDistOf (X.data.S.base.metric s) z q ≠ ⊤ :=
    DifferentialGeometry.riemannianEDistOf_ne_top _ _ _
  have hpos : 0 < (1 - η) * (2 * K + 1) := by
    have : 0 < 1 - η := by linarith
    positivity
  have hKlt : K < (1 - η) * (2 * K + 1) := by
    nlinarith [mul_nonneg hK0 (show (0 : ℝ) ≤ 1 - 2 * η by linarith)]
  have hc : (q : ModelChanged E X.data.M) ∈ riemannianBallOf
      (modelChangedMetric (X.data.S.base.metric s)) (Φ 0) ((1 - η) * (2 * K + 1)) := by
    rw [h0]
    have hed := modelChangedMetric_edist (X.data.S.base.metric s)
      (z : ModelChanged E X.data.M) (q : ModelChanged E X.data.M)
    have hlt : riemannianEDistOf (X.data.S.base.metric s) z q <
        ENNReal.ofReal ((1 - η) * (2 * K + 1)) := by
      rw [← ENNReal.ofReal_toReal hfin, ENNReal.ofReal_lt_ofReal_iff hpos]
      exact hzq.trans hKlt
    exact hed.trans_lt hlt
  obtain ⟨c, hc, hcq⟩ := hb hc
  rw [riemannianBallOf_euclideanMetric] at hc
  exact ⟨c, hc, hcq⟩

/-! ## The closure -/

/-- **(SC-R) over (R-D).** -/
theorem weakBckwdsDevNoExpansionRowSliceChart_of_children
    (hD : WeakBckwdsDevRowBallDistortionStatement.{u} E) :
    WeakBckwdsDevNoExpansionRowSliceChartStatement.{u} E := by
  intro η hη hη1 C₀
  obtain ⟨κ, hκ, hdist⟩ := hD
  have hC0 : 0 ≤ max C₀ 0 := le_max_right _ _
  have hCC : C₀ ≤ max C₀ 0 := le_max_left _ _
  set C : ℝ := max C₀ 0 with hC
  have hη₁ : 0 < min η (1 / 10) := lt_min hη (by norm_num)
  have hη₁η : min η (1 / 10) ≤ η := min_le_left _ _
  have hη₁t : min η (1 / 10) ≤ 1 / 10 := min_le_right _ _
  refine ⟨κ, 8 * C + 60, min η (1 / 10), 20 * C + 103, hκ, by positivity, hη₁,
    by positivity, 1 / 2, by norm_num, fun r hr t₂ ht₂ => ⟨1, one_pos, ?_⟩⟩
  intro X hreg t₀ ht₀ z₁ z₂ x' hd₁ hd₂ hcurv Φ hsrc h0 hctl z hz σ hσ q hq
  have step : ∀ a ∈ Icc (X.time - 131) X.time, ∀ b ∈ Icc (X.time - 131) X.time,
      |b - a| ≤ 2 → ∀ (p w : X.data.M) (r' : ℝ),
      (∀ w' : X.data.M, weakBckwdsDevDist X a p w' < r' →
        weakBckwdsDevDist X a z₁ w' < 8 * C + 60) →
      weakBckwdsDevDist X a p w < r' → weakBckwdsDevDist X b p w < 2 * r' := by
    intro a ha b hb hab p w r' hsub hpw
    have hlo : X.time - 131 ≤ min a b := le_min ha.1 hb.1
    have hhi : max a b ≤ X.time := max_le ha.2 hb.2
    exact hdist X a b hab (fun s hs => hreg ⟨hlo.trans hs.1, hs.2.trans hhi⟩) p w r'
      (fun s hs w' hw' => hcurv s ⟨hlo.trans hs.1, hs.2.trans hhi⟩ a ha w' (hsub w' hw')) hpw
  have hT : X.time ∈ Icc (X.time - 131) X.time := ⟨by linarith, le_rfl⟩
  have ht₀' : t₀ ∈ Icc (X.time - 131) X.time := ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩
  have hσ' : σ ∈ Icc (X.time - 131) X.time := ⟨by linarith [hσ.1, ht₂.1], hσ.2⟩
  have hdq : weakBckwdsDevDist X σ z q ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one hq
  have hself : ∀ (a r' : ℝ), r' ≤ 8 * C + 60 → ∀ w' : X.data.M,
      weakBckwdsDevDist X a z₁ w' < r' → weakBckwdsDevDist X a z₁ w' < 8 * C + 60 :=
    fun a r' hr' w' hw' => hw'.trans_le hr'
  -- (1) distances about `z₁`
  have s1 : weakBckwdsDevDist X X.time z₁ x' < 2 * (C + 1) :=
    step t₀ ht₀' X.time hT (abs_le.mpr ⟨by linarith [ht₀.2], by linarith [ht₀.1]⟩) z₁ x'
      (C + 1) (hself _ _ (by linarith)) (by linarith)
  have s2' : weakBckwdsDevDist X X.time z₁ z < 2 * C + 12 := by
    have := weakBckwdsDevDist_triangle X X.time z₁ x' z
    linarith
  have s2 : weakBckwdsDevDist X σ z₁ z < 2 * (2 * C + 12) :=
    step X.time hT σ hσ' (abs_le.mpr ⟨by linarith [hσ.1, ht₂.1], by linarith [hσ.2]⟩) z₁ z
      (2 * C + 12) (hself _ _ (by linarith)) s2'
  have s3' : weakBckwdsDevDist X σ z₁ q < 4 * C + 25 := by
    have := weakBckwdsDevDist_triangle X σ z₁ z q
    linarith
  have s3 : weakBckwdsDevDist X t₀ z₁ q < 2 * (4 * C + 25) :=
    step σ hσ' t₀ ht₀' (abs_le.mpr ⟨by linarith [hσ.2, ht₀.1], by linarith [hσ.1, ht₂.1,
      ht₀.2]⟩) z₁ q (4 * C + 25) (hself _ _ (by linarith)) s3'
  have hK : weakBckwdsDevDist X t₀ z₂ q < 10 * C + 50 := by
    have h1 := weakBckwdsDevDist_triangle X t₀ z₂ x' q
    have h2 := weakBckwdsDevDist_triangle X t₀ x' z₁ q
    rw [weakBckwdsDevDist_comm X t₀ x' z₁] at h2
    linarith
  -- (2) chart containment and recentring
  obtain ⟨c, hc, hcq⟩ := weakBckwdsDevChart_mem_image_of_dist_lt X t₀ (by linarith) Φ hsrc
    (show 2 * (10 * C + 50) + 1 < 20 * C + 103 by linarith) hctl h0 hK
  have hsub : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) (3 * r),
      x + c ∈ Φ.source := by
    intro x hx
    rw [hsrc, mem_ball_zero_iff]
    rw [mem_ball_zero_iff] at hx hc
    calc ‖x + c‖ ≤ ‖x‖ + ‖c‖ := norm_add_le _ _
      _ < 20 * C + 103 := by linarith [hr.2]
  have hsrc' := wideSlabRecentredChart_source Φ c _ Metric.isOpen_ball hsub
  have hctlΨ : WideSlabChartControlled X t₀ (min η (1 / 10))
      (wideSlabRecentredChart Φ c (Metric.ball 0 (3 * r)) Metric.isOpen_ball) := by
    intro x hx v
    rw [hsrc'] at hx
    rw [wideSlabRecentredChart_mfderiv Φ c _ Metric.isOpen_ball (hsub x hx)]
    exact hctl (x + c) (hsub x hx) v
  -- (3) the image lies in `B_T(x', 20)`
  have hd0 : ∀ v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) (3 * r),
      weakBckwdsDevDist X t₀ q (Φ (v + c) : X.data.M) < 2 := by
    intro v hv
    have h := weakBckwdsDevDist_lt_of_chartControlled hη₁.le
      (wideSlabRecentredChart Φ c (Metric.ball 0 (3 * r)) Metric.isOpen_ball) hsrc' hctlΨ hv
    rw [wideSlabRecentredChart_apply, wideSlabRecentredChart_apply, zero_add, hcq] at h
    have h3 : (1 + min η (1 / 10)) * (3 * r) ≤ 11 / 10 * (3 * r) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith [hr.1])
    linarith [hr.2]
  refine ⟨wideSlabRecentredChart Φ c (Metric.ball 0 (3 * r)) Metric.isOpen_ball, hsrc', ?_, ?_,
    hctlΨ.mono hη₁.le hη₁η hη1.le⟩
  · rw [wideSlabRecentredChart_apply, zero_add, hcq]
  · intro w hw
    rw [hsrc'] at hw
    refine ⟨(Φ (w + c) : X.data.M), rfl, ?_⟩
    have e1 : weakBckwdsDevDist X X.time q (Φ (w + c) : X.data.M) < 2 * 2 :=
      step t₀ ht₀' X.time hT (abs_le.mpr ⟨by linarith [ht₀.2], by linarith [ht₀.1]⟩) q _ 2
        (fun w' hw' => by
          have := weakBckwdsDevDist_triangle X t₀ z₁ q w'
          linarith) (hd0 w hw)
    have e2 : weakBckwdsDevDist X X.time z q < 2 * 2 :=
      step σ hσ' X.time hT (abs_le.mpr ⟨by linarith [hσ.2], by linarith [hσ.1, ht₂.1]⟩) z q 2
        (fun w' hw' => by
          have := weakBckwdsDevDist_triangle X σ z₁ z w'
          linarith) (by linarith)
    have e3 := weakBckwdsDevDist_triangle X X.time x' z q
    have e4 := weakBckwdsDevDist_triangle X X.time x' q (Φ (w + c) : X.data.M)
    linarith

/-! ## (R-D), proved -/

/-- **(R-D), proved.** `κ` from `ricciFlowPointwiseMetricDrift` at `λ = 1/2` gives
`g_b ≤ 2 g_a` on `B_a(p, r)`; `riemannianBallOf_subset_of_inner_le_mul` (`Q = 2`) gives
`d_b(p, q) < √2 r ≤ 2r`. -/
theorem weakBckwdsDevRowBallDistortion : WeakBckwdsDevRowBallDistortionStatement.{u} E := by
  obtain ⟨κ, hκ, hdrift⟩ := ricciFlowPointwiseMetricDrift (E := E) (1 / 2) (by norm_num)
  refine ⟨κ, hκ, ?_⟩
  intro X a b hab hreg p q r hcurv hpq
  have hr : 0 < r := lt_of_le_of_lt ENNReal.toReal_nonneg hpq
  obtain ⟨hab1, hab2⟩ := abs_le.mp hab
  have hcomp : ∀ y ∈ riemannianBallOf (modelChangedMetric (X.data.S.base.metric a))
      (p : ModelChanged E X.data.M) r, ∀ v : TangentSpace (𝓡 (Module.finrank ℝ E)) y,
      (modelChangedMetric (X.data.S.base.metric b)).inner y v v ≤
        2 * (modelChangedMetric (X.data.S.base.metric a)).inner y v v := by
    intro y hy v
    have hyd : weakBckwdsDevDist X a p (y : X.data.M) < r := by
      have hed := modelChangedMetric_edist (X.data.S.base.metric a)
        (p : ModelChanged E X.data.M) y
      have hy' : riemannianEDistOf (modelChangedMetric (X.data.S.base.metric a))
          (p : ModelChanged E X.data.M) y < ENNReal.ofReal r := hy
      exact ENNReal.toReal_lt_of_lt_ofReal (hed.symm.le.trans_lt hy')
    rcases le_total a b with h | h
    · rw [min_eq_left h, max_eq_right h] at hreg hcurv
      have hd := (hdrift X a b h hab2 hreg (y : X.data.M)
        (fun s hs => hcurv s hs _ hyd)).1 v
      linarith [hd.1, hd.2]
    · rw [min_eq_right h, max_eq_left h] at hreg hcurv
      have hd := (hdrift X b a h (by linarith) hreg (y : X.data.M)
        (fun s hs => hcurv s hs _ hyd)).1 v
      linarith [hd.1, hd.2]
  have hq : (q : ModelChanged E X.data.M) ∈ riemannianBallOf
      (modelChangedMetric (X.data.S.base.metric a)) (p : ModelChanged E X.data.M) r := by
    have hed := modelChangedMetric_edist (X.data.S.base.metric a)
      (p : ModelChanged E X.data.M) (q : ModelChanged E X.data.M)
    have hlt : riemannianEDistOf (X.data.S.base.metric a) p q < ENNReal.ofReal r := by
      rw [← ENNReal.ofReal_toReal (DifferentialGeometry.riemannianEDistOf_ne_top _ _ _),
        ENNReal.ofReal_lt_ofReal_iff hr]
      exact hpq
    exact hed.trans_lt hlt
  have h2 := DifferentialGeometry.riemannianBallOf_subset_of_inner_le_mul
    (modelChangedMetric (X.data.S.base.metric a)) (modelChangedMetric (X.data.S.base.metric b))
    (p : ModelChanged E X.data.M) (r := r) (Q := 2) two_pos hcomp hq
  have hed2 := modelChangedMetric_edist (X.data.S.base.metric b)
    (p : ModelChanged E X.data.M) (q : ModelChanged E X.data.M)
  have h2' : riemannianEDistOf (modelChangedMetric (X.data.S.base.metric b))
      (p : ModelChanged E X.data.M) (q : ModelChanged E X.data.M) <
      ENNReal.ofReal (Real.sqrt 2 * r) := h2
  have h3 : weakBckwdsDevDist X b p q < Real.sqrt 2 * r :=
    ENNReal.toReal_lt_of_lt_ofReal (hed2.symm.le.trans_lt h2')
  have hs2 : Real.sqrt 2 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  nlinarith

/-- **(SC-R) `WeakBckwdsDevNoExpansionRowSliceChartStatement`, proved.** -/
theorem weakBckwdsDevNoExpansionRowSliceChart :
    WeakBckwdsDevNoExpansionRowSliceChartStatement.{u} E :=
  weakBckwdsDevNoExpansionRowSliceChart_of_children weakBckwdsDevRowBallDistortion

end RicciFlow.Bamler.Structure
