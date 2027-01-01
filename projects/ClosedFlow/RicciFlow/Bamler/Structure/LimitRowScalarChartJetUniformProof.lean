/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowScalarChartJetC1Proof
import RicciFlow.Bamler.Structure.LimitRowThm1550ChartParabolicProof
import DifferentialGeometry.Analysis.Calculus.MapConvergence.Jet

/-! # (J1-a): uniform convergence of the coordinate two-jets (job J357)

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, Theorem 9.31 (`Thm_smooth_convergence`);
Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `eq_q_infty_idenitities` (l.5753).

`LimitRowScalarChartJetUniformStatement` (`LimitRowScalarChartJetC1Proof.lean`) is proved:
`J_k = lrsChartJet g_k T_k Ψ_k → J_∞ = lrsChartLimitJet c c'` uniformly on `B̄(w, ε)`.

*Proof.* Put `Φ_k = lrstRowMetricCoord g_k T_k ψ_k c c'`, `Φ_∞ = lrstChartMetricCoord c c'`
on `ℝ × V × V × V`. `D.exhausts` puts the chart image of `B̄(w, 3ε/2)` into `U_k` for
`k ≥ k₀`, so `Φ_k` is smooth on `U' = {x | (x.1, x.2.1) ∈ B(w, 3ε/2)}` there
(`lrhcgD_rowMetric_contDiffAt`); replacing `Φ_k` by `Φ_∞` for `k < k₀` keeps
`D.joint_metric`. Precomposing with `(σ, z) ↦ (σ, z, e_l, e_m)` and assembling the entries
gives `C^∞` convergence on compacta of `B(w, 3ε/2)` of the coefficient matrices `G_k → G_∞`,
hence uniform convergence of their full two-jets on `B̄(w, ε)` (`mapCInfConvergence_jet2`).
The `z`-two-jet is the image of the full two-jet under a fixed continuous linear map
(`lrsjuSliceCLM`, `lrsju_jet2_slice_eq`), and `J_k`, `J_∞` are the `z`-two-jets of `G_k`, `G_∞`.

Corollary: R-ball over (J1-b) alone.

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

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The `z`-slice of a two-jet on `ℝ × V` -/

/-- Precomposition with `inr : V → ℝ × V`. -/
def lrsjuPreInr (V X : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup X]
    [NormedSpace ℝ X] : ((ℝ × V) →L[ℝ] X) →L[ℝ] (V →L[ℝ] X) :=
  (ContinuousLinearMap.compL ℝ V (ℝ × V) X).flip (ContinuousLinearMap.inr ℝ ℝ V)

/-- The `z`-slice of a two-jet on `ℝ × V`: `(a, b, c) ↦ (a, b ∘ inr, v ↦ c(inr v) ∘ inr)`. -/
def lrsjuSliceCLM (V W : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
    [NormedSpace ℝ W] :
    (W × ((ℝ × V) →L[ℝ] W) × ((ℝ × V) →L[ℝ] (ℝ × V) →L[ℝ] W)) →L[ℝ]
      (W × (V →L[ℝ] W) × (V →L[ℝ] V →L[ℝ] W)) :=
  (ContinuousLinearMap.id ℝ W).prodMap ((lrsjuPreInr V W).prodMap
    ((ContinuousLinearMap.compL ℝ V ((ℝ × V) →L[ℝ] W) (V →L[ℝ] W) (lrsjuPreInr V W)).comp
      (lrsjuPreInr V ((ℝ × V) →L[ℝ] W))))

/-- **The `z`-two-jet of a function smooth on an open set of `ℝ × V` is the slice of its
two-jet.** -/
theorem lrsju_jet2_slice_eq {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {G : ℝ × V → W} {U : Set (ℝ × V)}
    (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G U) {q : ℝ × V} (hq : q ∈ U) :
    jet2 (fun z => G (q.1, z)) q.2 = lrsjuSliceCLM V W (jet2 G q) := by
  have hdG : ContDiffOn ℝ ∞ (fderiv ℝ G) U := hG.fderiv_of_isOpen hU (by simp)
  have hdiff : ∀ p ∈ U, DifferentiableAt ℝ G p := fun p hp =>
    (hG.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)
  have hdd : DifferentiableAt ℝ (fderiv ℝ G) q :=
    (hdG.contDiffAt (hU.mem_nhds hq)).differentiableAt (by simp)
  have hc : Continuous (fun y : V => ((q.1, y) : ℝ × V)) := by fun_prop
  have hev : (fun y => fderiv ℝ (fun z => G (q.1, z)) y) =ᶠ[𝓝 q.2]
      (fun y => lrsjuPreInr V W (fderiv ℝ G (q.1, y))) := by
    filter_upwards [hc.continuousAt.preimage_mem_nhds (hU.mem_nhds hq)] with y hy
    exact lrsj_fderiv_slice (p := (q.1, y)) (hdiff _ hy)
  have hH : HasFDerivAt (fun p => lrsjuPreInr V W (fderiv ℝ G p))
      ((lrsjuPreInr V W).comp (fderiv ℝ (fderiv ℝ G) q)) q :=
    (lrsjuPreInr V W).hasFDerivAt.comp q hdd.hasFDerivAt
  have h2 : fderiv ℝ (fun y => lrsjuPreInr V W (fderiv ℝ G (q.1, y))) q.2 =
      ((lrsjuPreInr V W).comp (fderiv ℝ (fderiv ℝ G) q)).comp
        (ContinuousLinearMap.inr ℝ ℝ V) := by
    rw [← hH.fderiv]
    exact lrsj_fderiv_slice (p := q) hH.differentiableAt
  have h1 : fderiv ℝ (fun z => G (q.1, z)) q.2 =
      (fderiv ℝ G q).comp (ContinuousLinearMap.inr ℝ ℝ V) := lrsj_fderiv_slice (hdiff q hq)
  simp only [jet2]
  rw [h1, hev.fderiv_eq, h2]
  rfl

/-- **`C^∞` convergence on compacta of an open `U ⊆ ℝ × V` gives uniform convergence of the
`z`-two-jets** on a compact `K ⊆ U`. -/
theorem lrsju_tendstoUniformlyOn_jet2_slice {V W : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] {U K : Set (ℝ × V)}
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) {G : ℕ → ℝ × V → W} {G₀ : ℝ × V → W}
    (h : MapCInfConvergenceOnCompacts U G G₀) (hG : ∀ k, ContDiffOn ℝ ∞ (G k) U)
    (hG₀ : ContDiffOn ℝ ∞ G₀ U) :
    TendstoUniformlyOn (fun k q => jet2 (fun z => G k (q.1, z)) q.2)
      (fun q => jet2 (fun z => G₀ (q.1, z)) q.2) atTop K := by
  have hu := tendstoUniformlyOn_of_cPConvergence
    (mapCInfConvergence_jet2 hU h hG hG₀ K hK hKU 0)
  have hL := (lrsjuSliceCLM V W).uniformContinuous.comp_tendstoUniformlyOn hu
  refine (hL.congr (Eventually.of_forall fun k q hq => ?_)).congr_right fun q hq => ?_
  · exact (lrsju_jet2_slice_eq hU (hG k) (hKU hq)).symm
  · exact (lrsju_jet2_slice_eq hU hG₀ (hKU hq)).symm

/-! ## (J1-a) -/

/-- **(J1-a) holds: the coordinate two-jets converge uniformly to the limit jet** on
`B̄(w, ε)`. -/
theorem limitRowScalarChartJetUniform : LimitRowScalarChartJetUniformStatement.{u} E := by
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
  have hu := lrsju_tendstoUniformlyOn_jet2_slice Metric.isOpen_ball (isCompact_closedBall w ε)
    (Metric.closedBall_subset_ball (by linarith)) hmat
    (fun k => contDiffOn_pi.2 fun l => contDiffOn_pi.2 fun m => hentc l m k)
    (contDiffOn_pi.2 fun l => contDiffOn_pi.2 fun m => hent₀c l m)
  refine (hu.congr ?_).congr_right ?_
  · filter_upwards [eventually_ge_atTop k₀] with k hk q hq
    have hσ : q.1 ∈ c.times := interior_subset
      (hKbs (Metric.closedBall_subset_closedBall (by linarith) hq)).1
    simp only [lrsChartJet]
    rw [lrstRead_slice_eq _ _ c c' hσ]
    congr 1
    funext z l m
    rw [hΦpos k hk]
    simp only [coefficientGram_apply, pullbackMetricCoefficients_apply, lrstRowMetricCoord, hσ,
      ↓reduceDIte]
  · intro q _
    simp only [lrsChartLimitJet]
    congr 1

/-! ## R-ball over (J1-b) alone -/

/-- **R-ball over (J1-b) alone** ((J1-a) is proved). -/
theorem limitRowScalarJetChartBall_of_jetDerivBound
    (hD : LimitRowScalarChartJetDerivBoundStatement.{u} E) :
    LimitRowScalarJetChartBallStatement.{u} E :=
  limitRowScalarJetChartBall_of_jetC1Children limitRowScalarChartJetUniform hD

end RicciFlow.Bamler.Structure
