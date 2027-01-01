/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitSliceComponentSurvivalGenProof
import RicciFlow.Bamler.Structure.CentredLimitCentreForwardSurvivalGenProof
import RicciFlow.Bamler.Structure.CentredLimitSplitReachBoundGenProof

/-! # Child (a3-iii) in dimension `n`, forward survival along the fiber component, proved

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, lines
7139–7142; Bamler II (`synthflow31-arxiv-2.tex`) `Thm_conv_parab_nbhd` = Theorem 9.58.
Target: `CentredLimitComponentForwardSurvivalStatementGen E n`
(`CentredLimitFiberTubeGenSplit.lean:211`), the port of P2
(`CentredLimitComponentForwardSurvivalStatement`), which at `n = 4` is proved over 7a-4 by
`centredLimitComponentForwardSurvival_of_floor` (`CentredLimitCentreForwardSurvivalClosed.lean`).
The port, with `n - 2` coordinates and row time `sᵢ` at shifted time `-1/2`:

* the dimension-free pieces are reused unchanged: `isPreconnected_prop_of_locally_iff`,
  `CentredLimitHalfForwardSurvives`, `halfRadiusChart_of_heights_of_survival`
  (`CentredLimitComponentForwardSurvival.lean`), `isOpenUnscathed_full_of_survival` and
  `mem_sliceBall_of_chart_lt` (`CentredLimitComponentOpenClosedProof.lean`);
* `halfForwardSurvivesGen_of_chart_lt` and `centredLimitComponentOpenClosedGen`: the open-closed
  child, over the proved 7a-5a `centredLimitHalfRadiusSmoothNbhdGen` (J254);
* `centredLimitHalfForwardSurvivesGen_centre`: the centre case, from the proved
  `centredLimitCentreForwardSurvivalGen'` at `r = 1/2`, `b = -1/4`;
* `centredLimitComponentForwardSurvivalGen`: (a3-iii), over the proved 7a-4
  `centredLimitFiberFloorLimitGen` (J245);
* corollaries: (a3-ii) `centredLimitSliceComponentSurvivalGen`, (a3)
  `centredLimitFiberTubeSurvivalGen` and `centredLimitFiberSurvivalGen` with no hypotheses.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
open Bamler Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The open-closed child in dimension `n` -/

/-- **Survival passes to chart-close floor limits, dimension `n`** (port of
`halfForwardSurvives_of_chart_lt`). If `c(q_a, -1/2)` is a within-`C` limit of row points with
`r_Rm(·, sᵢ) ≥ 1/2` and survives on `[-1/2, -1/4)`, and `d_{g'_{-1/2}}(q_a, q_b) < 1/4`, then
`c(q_b, -1/2)` survives on `[-1/2, -1/4)`. -/
theorem halfForwardSurvivesGen_of_chart_lt {n : ℕ} [NeZero (Module.finrank ℝ E)]
    (hdim : Module.finrank ℝ E = n) (hn : 2 ≤ n) (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ) (s : ℕ → ℝ) (p : ∀ i, (X i).data.M)
    (B : ℕ → Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ) (δ D : ℕ → ℝ)
    (h : CentredSplitRowsGen n (fiberFloorGen (n - 2)) A X y s p B δ D) (Y : ℝ)
    (hent : h.PastPoleEntropy Y) (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (h.pastLimitRow Y hent) φ R o).flow) (Iic (0 : ℝ)))
    (hlim : IsLimitRowSlabLimit (h.pastLimitRow Y hent) φ R C)
    (c : R.flow.RegularChart) (hc : (-1 / 2 : ℝ) ∈ c.times)
    (hint : (-1 / 2 : ℝ) ∈ interior c.times) (qa qb : c.Carrier)
    (hfl : ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ xs : ∀ j, (X (φ (σ j))).data.M,
      (∀ j, ENNReal.ofReal (1 / 2) ≤
        curvatureRadius (X (φ (σ j))).data.S (xs j) (s (φ (σ j)))) ∧
      CentredLimitPointsConverge C σ (fun _ => -1 / 2) xs (c.toSpaceTime (qa, ⟨-1 / 2, hc⟩)))
    (hd : riemannianEDistOf (I := 𝓡 c.dim) (c.metric (-1 / 2)) qa qb < ENNReal.ofReal (1 / 4))
    (ha : CentredLimitHalfForwardSurvives R (c.toSpaceTime (qa, ⟨-1 / 2, hc⟩))) :
    CentredLimitHalfForwardSurvives R (c.toSpaceTime (qb, ⟨-1 / 2, hc⟩)) := by
  intro hJ hcompat xb' hxb t ht1 ht2
  obtain ⟨σ, hσ, xs, hrad, hxs⟩ := hfl
  obtain ⟨xa', hxa, hfin⟩ := centredLimitHalfRadiusSmoothNbhdGen hdim hn A X y s p B δ D h Y
    hent φ R C hlim σ hσ xs hrad _ hxs hJ hcompat
  have htime : (((xa' : (R.flow.restrict hJ).SpaceTime).time : ℝ)) = -1 / 2 := by
    have h1 : (((R.flow.restrictSpaceTimeEquiv hJ
        (xa' : (R.flow.restrict hJ).SpaceTime)).val.time : ℝ)) =
        ((c.toSpaceTime (qa, ⟨-1 / 2, hc⟩)).time : ℝ) :=
      congrArg (fun v : R.flow.SpaceTime => (v.time : ℝ)) hxa
    exact h1.trans (centredLimitPointsConverge_time hxs)
  set ρ : ℝ := (t + 1 / 2 + 1 / 4) / 2 with hρ
  have hρ0 : 0 ≤ ρ := by rw [hρ]; linarith
  have hsq : Real.sqrt ρ ^ 2 = ρ := Real.sq_sqrt hρ0
  have hr4 : 1 / 4 < Real.sqrt ρ := by
    rw [Real.lt_sqrt (by norm_num)]
    linarith
  have hr2 : Real.sqrt ρ < 1 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    linarith
  have hH := isOpenUnscathed_full_of_survival R hJ hcompat xa' htime hfin
    (ha hJ hcompat xa' hxa) (Real.sqrt ρ) (by linarith) hr2
  have hmem := mem_sliceBall_of_chart_lt R hJ hcompat c hc hint qa qb
    (hd.trans_le (ENNReal.ofReal_le_ofReal hr4.le)) xa' xb' hxa hxb
  have htJ : t ∈ Ioo (-3 / 4 : ℝ) (-1 / 4) := ⟨by linarith, ht2⟩
  refine hH.2 xb' hmem ⟨?_, htJ⟩
  change t ∈ Ioo ((((xa' : (R.flow.restrict hJ).SpaceTime).time : ℝ)) - Real.sqrt ρ ^ 2)
    ((((xa' : (R.flow.restrict hJ).SpaceTime).time : ℝ)) + Real.sqrt ρ ^ 2)
  rw [hsq, htime]
  constructor <;> linarith

/-- **The open-closed child of (a3-iii), dimension `n`** (port of
`centredLimitComponentOpenClosed`): on a set `K` of floor limits in the chart slice, survival on
`[-1/2, -1/4)` is locally constant (neighbourhood: chart slice distance `< 1/4`). -/
theorem centredLimitComponentOpenClosedGen {n : ℕ} [NeZero (Module.finrank ℝ E)]
    (hdim : Module.finrank ℝ E = n) (hn : 2 ≤ n) (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ) (s : ℕ → ℝ) (p : ∀ i, (X i).data.M)
    (B : ℕ → Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ) (δ D : ℕ → ℝ)
    (h : CentredSplitRowsGen n (fiberFloorGen (n - 2)) A X y s p B δ D) (Y : ℝ)
    (hent : h.PastPoleEntropy Y) (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (h.pastLimitRow Y hent) φ R o).flow) (Iic (0 : ℝ)))
    (hlim : IsLimitRowSlabLimit (h.pastLimitRow Y hent) φ R C)
    (c : R.flow.RegularChart) (hc : (-1 / 2 : ℝ) ∈ c.times)
    (hint : (-1 / 2 : ℝ) ∈ interior c.times) (K : Set c.Carrier)
    (hK : ∀ q ∈ K, ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ xs : ∀ j, (X (φ (σ j))).data.M,
      (∀ j, ENNReal.ofReal (1 / 2) ≤
        curvatureRadius (X (φ (σ j))).data.S (xs j) (s (φ (σ j)))) ∧
      CentredLimitPointsConverge C σ (fun _ => -1 / 2) xs (c.toSpaceTime (q, ⟨-1 / 2, hc⟩))) :
    ∀ q₁ ∈ K, ∃ U ∈ 𝓝 q₁, ∀ q₂ ∈ U ∩ K,
      (CentredLimitHalfForwardSurvives R (c.toSpaceTime (q₁, ⟨-1 / 2, hc⟩)) ↔
        CentredLimitHalfForwardSurvives R (c.toSpaceTime (q₂, ⟨-1 / 2, hc⟩))) := by
  intro q₁ hq₁
  have hU : {q : c.Carrier | riemannianEDistOf (I := 𝓡 c.dim) (c.metric (-1 / 2)) q₁ q <
      ENNReal.ofReal (1 / 4)} ∈ 𝓝 q₁ := by
    have h := (c.eventually_riemannianEDistOf_metric_lt hc q₁
      (ENNReal.ofReal_pos.2 (show (0 : ℝ) < 1 / 4 by norm_num))).curry
    exact h.self_of_nhdsWithin ⟨mem_Iic.2 le_rfl, hc⟩
  refine ⟨_, hU, fun q₂ hq₂ => ⟨fun h₁ => ?_, fun h₂ => ?_⟩⟩
  · exact halfForwardSurvivesGen_of_chart_lt hdim hn A X y s p B δ D h Y hent φ R C hlim c
      hc hint q₁ q₂ (hK q₁ hq₁) hq₂.1 h₁
  · exact halfForwardSurvivesGen_of_chart_lt hdim hn A X y s p B δ D h Y hent φ R C hlim c
      hc hint q₂ q₁ (hK q₂ hq₂.2)
      ((riemannianEDistOf_comm _ _ _).trans_lt hq₂.1) h₂

/-! ## The centre case in dimension `n` -/

/-- **The centre survives on `[-1/2, -1/4)`, dimension `n`** (port of
`centredLimitHalfForwardSurvives_centre`): `centredLimitCentreForwardSurvivalGen'` at
`r = 1/2`, `b = -1/4`. -/
theorem centredLimitHalfForwardSurvivesGen_centre {n : ℕ} [NeZero (Module.finrank ℝ E)]
    (hdim : Module.finrank ℝ E = n) (hn : 2 ≤ n) {A : ℝ}
    {X : ℕ → ClosedUnitRicciSource.{u} E} {y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ}
    {s : ℕ → ℝ} {p : ∀ i, (X i).data.M} {B : ℕ → Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ}
    {δ D : ℕ → ℝ} (h : CentredSplitRowsGen n (fiberFloorGen (n - 2)) A X y s p B δ D) {Y : ℝ}
    (hent : h.PastPoleEntropy Y) {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (h.pastLimitRow Y hent) φ R o).flow) (Iic (0 : ℝ))}
    (hlim : IsLimitRowSlabLimit (h.pastLimitRow Y hent) φ R C) {κ : ℕ → ℕ} (hκ : StrictMono κ)
    {x : R.flow.SpaceTime}
    (hx : CentredLimitPointsConverge C κ (fun _ => -1 / 2) (fun j => p (φ (κ j))) x) :
    CentredLimitHalfForwardSurvives R x := by
  have key : ∀ a : ℝ, ∀ ha : a = -1 / 2 - (1 / 2) ^ 2,
      ∀ (hJ : Ioo a (-1 / 4) ⊆ R.times)
        (hcompat : ∀ c d : (R.flow.restrict hJ).RegularChart,
          c.toRegularPartChart.Compatible d.toRegularPartChart)
        (x' : (R.flow.restrict hJ).regularPart),
        (R.flow.restrictSpaceTimeEquiv hJ (x' : (R.flow.restrict hJ).SpaceTime)).val = x →
        ∀ t : ℝ, -1 / 2 ≤ t → t < -1 / 4 →
          t ∈ ((R.flow.restrict hJ).regularPartSpacetime ordConnected_Ioo
            (Ioo_nontrivial_of_lt (show a < -1 / 4 by rw [ha]; norm_num)) hcompat).survivalTimes
              x' := by
    intro a ha
    subst ha
    exact fun hJ hcompat x' hx' t ht htb => centredLimitCentreForwardSurvivalGen' hdim hn (1 / 2)
      (-1 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h hent hlim hκ hx hJ
      hcompat x' hx' t ht htb
  exact key (-3 / 4) (by norm_num)

/-! ## (a3-iii) and its corollaries -/

/-- **Child (a3-iii), P2 in dimension `n`, proved** (port of
`centredLimitComponentForwardSurvival_of_children`). Survival on `[-1/2, -1/4)` holds at `q`
(the centre case, `c(q, -1/2) = c₀(q₀, -1/2) = lim pᵢ`), is locally constant on the component
(the open-closed child, each point a floor limit by the proved 7a-4
`centredLimitFiberFloorLimitGen`), hence holds at `q'` by connectedness; then 7a-5a at the floor
sequence of `q'` and the glue `halfRadiusChart_of_heights_of_survival` give the chart. -/
theorem centredLimitComponentForwardSurvivalGen {n : ℕ} :
    CentredLimitComponentForwardSurvivalStatementGen.{u} E n := by
  intro _ hdim hn A X y s p B δ D h Y hent φ R C hlim κ hκ c₀ q₀ hq₀ hc₀d hc₀t hconv
    κ' hκ' yfun hT c hc hint hcd q hx q' hq'
  set Kc := connectedComponentIn {q'' | ∀ a, yfun a (c.toSpaceTime (q'', ⟨-1 / 2, hc⟩)) = 0} q
    with hKc
  have hfl : ∀ q₂ ∈ Kc, ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ xs : ∀ j, (X (φ (σ j))).data.M,
      (∀ j, ENNReal.ofReal (1 / 2) ≤
        curvatureRadius (X (φ (σ j))).data.S (xs j) (s (φ (σ j)))) ∧
      CentredLimitPointsConverge C σ (fun _ => -1 / 2) xs (c.toSpaceTime (q₂, ⟨-1 / 2, hc⟩)) := by
    intro q₂ hq₂
    obtain ⟨κ'', hκ'', xs, hrad, hxs⟩ :=
      centredLimitFiberFloorLimitGen hdim hn A X y s p B δ D h Y hent φ R C hlim κ hκ c₀ q₀ hq₀
        hc₀d hc₀t hconv κ' hκ' yfun hT c hc hint hcd q hx q₂ hq₂
    exact ⟨κ ∘ κ' ∘ κ'', hκ.comp (hκ'.comp hκ''), xs, hrad, hxs⟩
  have hqK : q ∈ Kc :=
    mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨q', hq'⟩)
  have hsq : CentredLimitHalfForwardSurvives R (c.toSpaceTime (q, ⟨-1 / 2, hc⟩)) := by
    rw [hx]
    exact centredLimitHalfForwardSurvivesGen_centre hdim hn h hent hlim hκ hconv
  have hsq' : CentredLimitHalfForwardSurvives R (c.toSpaceTime (q', ⟨-1 / 2, hc⟩)) :=
    isPreconnected_prop_of_locally_iff isPreconnected_connectedComponentIn
      (fun q₂ => CentredLimitHalfForwardSurvives R (c.toSpaceTime (q₂, ⟨-1 / 2, hc⟩)))
      (centredLimitComponentOpenClosedGen hdim hn A X y s p B δ D h Y hent φ R C hlim c hc hint
        Kc hfl) hqK hq' hsq
  obtain ⟨σ, hσ, xs, hrad, hxs⟩ := hfl q' hq'
  have hR : R.times = Iic 0 := hlim.2.1
  have hJ : Ioo (-3 / 4 : ℝ) (-1 / 4) ⊆ R.times := by
    rw [hR]
    intro r hr
    exact (show r ≤ 0 by linarith [hr.2])
  have hcompat := restrict_regularCharts_compatible R.flow
    (hlim.2.2.2.1 (Iic 0) subset_rfl).concentrated hJ
  obtain ⟨x', hx'eq, hfin⟩ := centredLimitHalfRadiusSmoothNbhdGen hdim hn A X y s p B δ D h Y
    hent φ R C hlim σ hσ xs hrad _ hxs hJ hcompat
  exact halfRadiusChart_of_heights_of_survival R _ (centredLimitPointsConverge_time hxs) hJ
    hcompat x' hx'eq hfin (hsq' hJ hcompat x' hx'eq)

/-- **Child (a3-ii) in dimension `n`, with no open children.** -/
theorem centredLimitSliceComponentSurvivalGen {n : ℕ} :
    CentredLimitSliceComponentSurvivalStatementGen.{u} E n :=
  centredLimitSliceComponentSurvivalGen_of_component centredLimitComponentForwardSurvivalGen

/-- **Child (a3) in dimension `n`, with no open children.** -/
theorem centredLimitFiberTubeSurvivalGen {n : ℕ} :
    CentredLimitFiberTubeSurvivalStatementGen.{u} E n :=
  centredLimitFiberTubeSurvivalGen_of_component centredLimitComponentForwardSurvivalGen

/-- **FiberSurvivalGen in dimension `n`, with no open children** (over the proved
`centredLimitFiberSurvivalGen_of_tube`, J235). -/
theorem centredLimitFiberSurvivalGen {n : ℕ} :
    CentredLimitFiberSurvivalStatementGen.{u} E n :=
  centredLimitFiberSurvivalGen_of_tube centredLimitFiberTubeSurvivalGen

end RicciFlow.Bamler.Structure
