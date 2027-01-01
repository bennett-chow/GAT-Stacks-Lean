/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowScalarChartJetDerivBoundProof

/-! # Uniform `C³` bounds of the chart coefficient matrices (job J369)

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, Theorem 9.31 (`Thm_smooth_convergence`);
Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `eq_q_infty_idenitities` (l.5753).

`LimitRowScalarChartGramC3BoundStatement` (`LimitRowScalarChartJetDerivBoundProof.lean`) is
proved: with `G_k = lrsChartGram g_k T_k Ψ_k`, eventually `G_k` is `C^∞` at every point of
`B̄(w, ε)` and `‖D¹G_k‖ + ‖D²G_k‖ + ‖D³G_k‖` is bounded there uniformly in `k`.

*Proof.* As in J357 (`limitRowScalarChartJetUniform`): `D.exhausts` puts the chart image of
`B̄(w, 3ε/2)` into `U_k` for `k ≥ k₀`, so the row coefficients `Φ_k` are smooth on
`U' = {x | (x.1, x.2.1) ∈ B(w, 3ε/2)}` (`lrhcgD_rowMetric_contDiffAt`); with `Φ_k` replaced by
the limit coefficients for `k < k₀`, `D.joint_metric` gives `C^∞` convergence on compacta of
`B(w, 3ε/2)` of the coefficient matrices `Gm_k(y) = (Φ_k(y, e_l, e_m))_{lm}` to the limit ones
(`mapCInfConvergence_pi`). `C^∞` convergence on compacta bounds each derivative eventually on
the compact `B̄(w, ε)` (`lrsgc_eventually_iteratedFDeriv_bound`), and `G_k = Gm_k` near every
point of `B̄(w, ε)` for `k ≥ k₀` (`lrstRead_slice_eq`).

Corollaries: R-ball, (R-space) and (R-time) hold unconditionally.

No WC1, WC2, PW-*, K′, D, D-K, K1, `LemWeakBckwdsPseudo`, SC or FX statement, no `hstar`, B1 or
`NashRowOriginalRadius*` is an input; the draft `LimitRowSplittingCoordBoundProof` is not
imported.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Analysis
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor.Coordinates (chartModelBasis)
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Geometry
open scoped Manifold ContDiff Topology

universe u uE

namespace RicciFlow.Bamler.Structure

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup

/-- **`C^∞` convergence on compacta eventually bounds each derivative** on a compact `K ⊆ U`. -/
theorem lrsgc_eventually_iteratedFDeriv_bound {X W : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup W] [NormedSpace ℝ W] {U K : Set X}
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) {G : ℕ → X → W} {G₀ : X → W}
    (h : MapCInfConvergenceOnCompacts U G G₀) (hG : ∀ k, ContDiffOn ℝ ∞ (G k) U)
    (hG₀ : ContDiffOn ℝ ∞ G₀ U) (r : ℕ) :
    ∃ B : ℝ, ∀ᶠ k in atTop, ∀ q ∈ K, ‖iteratedFDeriv ℝ r (G k) q‖ ≤ B := by
  have hr : ((r : ℕ∞) : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  have hc : ContinuousOn (fun x => iteratedFDeriv ℝ r G₀ x) K := fun x hx =>
    ((hG₀.contDiffAt (hU.mem_nhds (hKU hx))).continuousAt_iteratedFDeriv hr).continuousWithinAt
  obtain ⟨C₀, hC₀⟩ := hK.exists_bound_of_continuousOn hc
  obtain ⟨k₀, hk₀⟩ := h K hK hKU r 1 one_pos
  refine ⟨1 + C₀, eventually_atTop.2 ⟨k₀, fun k hk q hq => ?_⟩⟩
  have hb := hk₀ k hk r le_rfl q hq
  have hsub : iteratedFDeriv ℝ r (fun y => G k y - G₀ y) q =
      iteratedFDeriv ℝ r (G k) q - iteratedFDeriv ℝ r G₀ q :=
    iteratedFDeriv_sub_apply (𝕜 := ℝ) (i := r) (x := q)
      (((hG k).contDiffAt (hU.mem_nhds (hKU hq))).of_le hr)
      ((hG₀.contDiffAt (hU.mem_nhds (hKU hq))).of_le hr)
  rw [mapDerivNorm, hsub] at hb
  have h0 := hC₀ q hq
  calc ‖iteratedFDeriv ℝ r (G k) q‖
      = ‖(iteratedFDeriv ℝ r (G k) q - iteratedFDeriv ℝ r G₀ q) +
          iteratedFDeriv ℝ r G₀ q‖ := by rw [sub_add_cancel]
    _ ≤ 1 + C₀ := (norm_add_le _ _).trans (add_le_add hb h0)

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The coefficient matrices are eventually `C^∞` with uniform `C³` bounds** on `B̄(w, ε)`
(`LimitRowScalarChartGramC3BoundStatement`). -/
theorem limitRowScalarChartGramC3Bound : LimitRowScalarChartGramC3BoundStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ M a hlt hS hI hIn hcompat D c c' hc' w ε hε hball
  classical
  set Star := limitRowStar Z φ R C M a hI hIn hcompat with hStar
  set Kb : Set (ℝ × EuclideanSpace ℝ (Fin c.dim)) := Metric.closedBall w (3 * ε / 2) with hKb
  have hKbc : IsCompact Kb := isCompact_closedBall w _
  have hKbs : Kb ⊆ lrstChartRegion₀ c c' Star :=
    (Metric.closedBall_subset_ball (by linarith)).trans hball
  have hw : w ∈ lrstChartRegion₀ c c' Star := hball (Metric.mem_ball_self (by linarith))
  have hwt : w.1 ∈ c.times := interior_subset hw.1
  set d₀ := c.toSpaceTime (c'.symm w.2, ⟨w.1, hwt⟩) with hd₀
  set Lr := lrstRead (fun x : R.flow.SpaceTime => x) d₀ c c' '' Kb with hLrdef
  have hrc : ContinuousOn (lrstRead (fun x : R.flow.SpaceTime => x) d₀ c c') Kb :=
    (continuousOn_lrstRead_id c c' d₀).mono fun q hq =>
      ⟨interior_subset (hKbs hq).1, (hKbs hq).2.1⟩
  have hLrc : IsCompact Lr := hKbc.image_of_continuousOn hrc
  have hLrs : Lr ⊆ Star := by
    rintro _ ⟨q, hq, rfl⟩
    exact ((mem_lrstChartRegion₀_iff c c' d₀ _ q).1 (hKbs hq)).2.2
  obtain ⟨k₁, hk₁⟩ := eventually_atTop.1 (D.exhausts Lr hLrc hLrs)
  set k₀ := max k₁ M with hk₀
  have hreg : ∀ k, k₀ ≤ k → ∀ q ∈ Kb, q ∈ lrstChartRegion₀ c c' (D.domain k) :=
    fun k hk q hq => (mem_lrstChartRegion₀_iff c c' d₀ _ q).2 ⟨(hKbs hq).1, (hKbs hq).2.1,
      hk₁ k ((le_max_left _ _).trans hk) ⟨q, hq, rfl⟩⟩
  have hst : ∀ k, k₀ ≤ k → (Z (φ k)).shiftStart < a := fun k hk => by
    have h := hlt (k - M)
    rwa [Nat.sub_add_cancel ((le_max_right _ _).trans hk)] at h
  -- the row coefficients, replaced by the limit ones before `k₀`
  set Φ : ℕ → ℝ × EuclideanSpace ℝ (Fin c.dim) × EuclideanSpace ℝ (Fin c.dim) ×
      EuclideanSpace ℝ (Fin c.dim) → ℝ := fun k =>
    if k₀ ≤ k then lrstRowMetricCoord (Z (φ k)).S.base.metric (Z (φ k)).T (D.map k) c c'
    else lrstChartMetricCoord c c' with hΦ
  have hΦpos : ∀ k, k₀ ≤ k →
      Φ k = lrstRowMetricCoord (Z (φ k)).S.base.metric (Z (φ k)).T (D.map k) c c' :=
    fun k hk => ite_eq_left hk
  set U' : Set (ℝ × EuclideanSpace ℝ (Fin c.dim) × EuclideanSpace ℝ (Fin c.dim) ×
      EuclideanSpace ℝ (Fin c.dim)) := {x | (x.1, x.2.1) ∈ Metric.ball w (3 * ε / 2)} with hU'
  have hU'o : IsOpen U' := Metric.isOpen_ball.preimage (by fun_prop)
  have hU'K : ∀ x ∈ U', ((x.1, x.2.1) : ℝ × EuclideanSpace ℝ (Fin c.dim)) ∈ Kb :=
    fun x hx => Metric.ball_subset_closedBall hx
  have hU'reg : U' ⊆ lrstChartRegion c c' Star := fun x hx => hKbs (hU'K x hx)
  have hΦ₀c : ContDiffOn ℝ ∞ (lrstChartMetricCoord c c') U' := fun x hx =>
    (lrgt_contDiffAt_chartMetricCoord c hc' (hU'reg hx).1 (hU'reg hx).2.1).contDiffWithinAt
  have hΦc : ∀ k, ContDiffOn ℝ ∞ (Φ k) U' := by
    intro k
    by_cases hk : k₀ ≤ k
    · rw [hΦpos k hk]
      intro x hx
      have hx' : x ∈ lrstChartRegion c c' (D.domain k) := hreg k hk _ (hU'K x hx)
      exact (lrhcgD_rowMetric_contDiffAt D.toPrimeOfId.toMaps c hc' k (hst k hk)
        hx').contDiffWithinAt
    · have h : Φ k = lrstChartMetricCoord c c' := ite_eq_right hk
      rw [h]
      exact hΦ₀c
  have hconv : MapCInfConvergenceOnCompacts U' Φ (lrstChartMetricCoord c c') := by
    refine MapCInfConvergenceOnCompacts.congr_eventually
      (fun K hK hKU p => D.joint_metric c c' hc' K hK (hKU.trans hU'reg) p) hU'o ?_
      fun _ _ => rfl
    filter_upwards [eventually_ge_atTop k₀] with k hk x _
    exact congrFun (hΦpos k hk) x
  -- the coefficient matrices
  have hι : ∀ l m : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin c.dim))),
      ContDiff ℝ ∞ (fun y : ℝ × EuclideanSpace ℝ (Fin c.dim) =>
        (y.1, y.2, chartModelBasis (EuclideanSpace ℝ (Fin c.dim)) l,
          chartModelBasis (EuclideanSpace ℝ (Fin c.dim)) m)) :=
    fun l m => contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)
  have hmaps : ∀ l m : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin c.dim))),
      MapsTo (fun y : ℝ × EuclideanSpace ℝ (Fin c.dim) =>
        (y.1, y.2, chartModelBasis (EuclideanSpace ℝ (Fin c.dim)) l,
          chartModelBasis (EuclideanSpace ℝ (Fin c.dim)) m)) (Metric.ball w (3 * ε / 2)) U' :=
    fun l m y hy => hy
  have hentc : ∀ l m k, ContDiffOn ℝ ∞ (fun y : ℝ × EuclideanSpace ℝ (Fin c.dim) =>
      Φ k (y.1, y.2, chartModelBasis (EuclideanSpace ℝ (Fin c.dim)) l,
        chartModelBasis (EuclideanSpace ℝ (Fin c.dim)) m)) (Metric.ball w (3 * ε / 2)) :=
    fun l m k => (hΦc k).comp (hι l m).contDiffOn (hmaps l m)
  have hent₀c : ∀ l m, ContDiffOn ℝ ∞ (fun y : ℝ × EuclideanSpace ℝ (Fin c.dim) =>
      lrstChartMetricCoord c c' (y.1, y.2, chartModelBasis (EuclideanSpace ℝ (Fin c.dim)) l,
        chartModelBasis (EuclideanSpace ℝ (Fin c.dim)) m)) (Metric.ball w (3 * ε / 2)) :=
    fun l m => hΦ₀c.comp (hι l m).contDiffOn (hmaps l m)
  have hent : ∀ l m, MapCInfConvergenceOnCompacts (Metric.ball w (3 * ε / 2))
      (fun k (y : ℝ × EuclideanSpace ℝ (Fin c.dim)) =>
        Φ k (y.1, y.2, chartModelBasis (EuclideanSpace ℝ (Fin c.dim)) l,
          chartModelBasis (EuclideanSpace ℝ (Fin c.dim)) m))
      (fun y => lrstChartMetricCoord c c' (y.1, y.2,
        chartModelBasis (EuclideanSpace ℝ (Fin c.dim)) l,
        chartModelBasis (EuclideanSpace ℝ (Fin c.dim)) m)) := fun l m =>
    hconv.precomp Metric.isOpen_ball hU'o (hι l m).contDiffOn (hmaps l m) hΦc hΦ₀c
  have hrow : ∀ l, MapCInfConvergenceOnCompacts (Metric.ball w (3 * ε / 2))
      (fun k (y : ℝ × EuclideanSpace ℝ (Fin c.dim)) m =>
        Φ k (y.1, y.2, chartModelBasis (EuclideanSpace ℝ (Fin c.dim)) l,
          chartModelBasis (EuclideanSpace ℝ (Fin c.dim)) m))
      (fun y m => lrstChartMetricCoord c c' (y.1, y.2,
        chartModelBasis (EuclideanSpace ℝ (Fin c.dim)) l,
        chartModelBasis (EuclideanSpace ℝ (Fin c.dim)) m)) := fun l =>
    mapCInfConvergence_pi Metric.isOpen_ball (hent l) (fun m k => hentc l m k) (hent₀c l)
  have hmat := mapCInfConvergence_pi Metric.isOpen_ball hrow
    (fun l k => contDiffOn_pi.2 fun m => hentc l m k)
    (fun l => contDiffOn_pi.2 fun m => hent₀c l m)
  have hGm : ∀ k, ContDiffOn ℝ ∞ (fun (y : ℝ × EuclideanSpace ℝ (Fin c.dim)) l m =>
      Φ k (y.1, y.2, chartModelBasis (EuclideanSpace ℝ (Fin c.dim)) l,
        chartModelBasis (EuclideanSpace ℝ (Fin c.dim)) m)) (Metric.ball w (3 * ε / 2)) :=
    fun k => contDiffOn_pi.2 fun l => contDiffOn_pi.2 fun m => hentc l m k
  have hGm₀ : ContDiffOn ℝ ∞ (fun (y : ℝ × EuclideanSpace ℝ (Fin c.dim)) l m =>
      lrstChartMetricCoord c c' (y.1, y.2, chartModelBasis (EuclideanSpace ℝ (Fin c.dim)) l,
        chartModelBasis (EuclideanSpace ℝ (Fin c.dim)) m)) (Metric.ball w (3 * ε / 2)) :=
    contDiffOn_pi.2 fun l => contDiffOn_pi.2 fun m => hent₀c l m
  have hK : Metric.closedBall w ε ⊆ Metric.ball w (3 * ε / 2) :=
    Metric.closedBall_subset_ball (by linarith)
  obtain ⟨B₁, hB₁⟩ := lrsgc_eventually_iteratedFDeriv_bound Metric.isOpen_ball
    (isCompact_closedBall w ε) hK hmat hGm hGm₀ 1
  obtain ⟨B₂, hB₂⟩ := lrsgc_eventually_iteratedFDeriv_bound Metric.isOpen_ball
    (isCompact_closedBall w ε) hK hmat hGm hGm₀ 2
  obtain ⟨B₃, hB₃⟩ := lrsgc_eventually_iteratedFDeriv_bound Metric.isOpen_ball
    (isCompact_closedBall w ε) hK hmat hGm hGm₀ 3
  refine ⟨B₁ + B₂ + B₃, ?_⟩
  filter_upwards [hB₁, hB₂, hB₃, eventually_ge_atTop k₀] with k h1 h2 h3 hk q hq
  have hq' : Metric.ball w (3 * ε / 2) ∈ 𝓝 q := Metric.isOpen_ball.mem_nhds (hK hq)
  have heq : lrsChartGram (Z (φ k)).S.base.metric (Z (φ k)).T
      (lrstRead (D.map k) (Z (φ k)).p c c') =ᶠ[𝓝 q]
      fun (y : ℝ × EuclideanSpace ℝ (Fin c.dim)) l m =>
        Φ k (y.1, y.2, chartModelBasis (EuclideanSpace ℝ (Fin c.dim)) l,
          chartModelBasis (EuclideanSpace ℝ (Fin c.dim)) m) := by
    filter_upwards [hq'] with y hy
    have hσ : y.1 ∈ c.times := interior_subset (hKbs (Metric.ball_subset_closedBall hy)).1
    simp only [lrsChartGram]
    rw [lrstRead_slice_eq _ _ c c' hσ]
    funext l m
    rw [hΦpos k hk]
    simp only [coefficientGram_apply, pullbackMetricCoefficients_apply, lrstRowMetricCoord, hσ,
      ↓reduceDIte]
  refine ⟨((hGm k).contDiffAt hq').congr_of_eventuallyEq heq, ?_⟩
  rw [(heq.iteratedFDeriv ℝ 1).eq_of_nhds, (heq.iteratedFDeriv ℝ 2).eq_of_nhds,
    (heq.iteratedFDeriv ℝ 3).eq_of_nhds]
  linarith [h1 q hq, h2 q hq, h3 q hq]

/-- **R-ball holds** (unconditional). -/
theorem limitRowScalarJetChartBall : LimitRowScalarJetChartBallStatement.{u} E :=
  limitRowScalarJetChartBall_of_gramC3 limitRowScalarChartGramC3Bound

/-- **(R-space) and (R-time) hold** (unconditional). -/
theorem limitRowScalarJetOnCompact :
    LimitRowScalarSpaceJetOnCompactStatement.{u} E ∧
      LimitRowScalarTimeJetOnCompactStatement.{u} E :=
  limitRowScalarJetOnCompact_of_gramC3 limitRowScalarChartGramC3Bound

end RicciFlow.Bamler.Structure
