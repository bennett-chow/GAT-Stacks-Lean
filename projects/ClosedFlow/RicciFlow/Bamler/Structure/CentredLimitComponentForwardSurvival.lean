/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitForwardSurvivalDist
import RicciFlow.Bamler.Structure.CentredLimitHalfRadiusSmoothNbhdProof

/-! # P2: the half-radius chart along the fiber component, by connectedness

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, lines
7139–7142 ("the component `Σ⁰_∞` of `Σ∞` that contains `x∞` is complete and every point of
`Σ⁰_∞` survives within `ℛ` until any time of `(-3/2, -1/2)`"); Bamler II (`synthflow31-arxiv-2.tex`)
`Thm_conv_parab_nbhd` = Theorem 9.58 (l.6202–6215).

**OFF-ROUTE note.** For child 7a (`CentredLimitFiberSurvivalStatement`), the single-point
children 7a-5 (`CentredLimitHalfRadiusChartStatement`) and 7a-5b
(`CentredLimitHalfRadiusForwardSurvivalStatement`, and its general sibling
`CentredLimitForwardSurvivalStatement`) are OFF-ROUTE: forward survival from one radius bound
has no known route (Theorem 9.58 allows death, Bamler II Example l.6217–6225). They are replaced
on the 7a route by P2, `CentredLimitComponentForwardSurvivalStatement`, which has the binders
of 7a-4 (`CentredLimitFiberFloorLimitStatement`) and the conclusion of 7a-5 at every point `q'`
of the fiber component through `x∞`.

## Proof of P2 over its children

`centredLimitComponentForwardSurvival_of_children` closes P2 over
- 7a-4 `CentredLimitFiberFloorLimitStatement` (Lane A's node, a binder): every point of the
  component is a within-`C` limit of row points of radius `≥ 1/2`;
- the P1 centre corollary `CentredLimitForwardSurvivalCentreStatement`
  (`CentredLimitForwardSurvivalDist.lean`) at `r = 1/2`, `t₀ = -1/2`, `b = -1/4`: the point over
  `x∞` survives on `[-1/2, -1/4)`;
- the open-closed child `CentredLimitComponentOpenClosedStatement`: survival on `[-1/2, -1/4)`
  is locally constant on any set of floor limits in the chart slice;
- the proved 7a-5a `centredLimitHalfRadiusSmoothNbhd` and the glue of
  `centredLimitHalfRadiusChart_of_children` (`exists_regularChart_of_isUnscathed_restrict_Ioo`),
  the death clause being excluded by survival.

The connectedness step (`isPreconnected_prop_of_locally_iff`) is proved here.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
open Bamler Bamler.MetricFlowPair
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The connectedness step -/

/-- **A locally constant property on a preconnected set is constant.** If every point of `S`
has a neighbourhood on whose trace in `S` the property `P` agrees with its value at the point,
then `P` holds on all of `S` as soon as it holds at one point of `S`. -/
theorem isPreconnected_prop_of_locally_iff {α : Type*} [TopologicalSpace α] {S : Set α}
    (hS : IsPreconnected S) (P : α → Prop)
    (hloc : ∀ x ∈ S, ∃ U ∈ 𝓝 x, ∀ y ∈ U ∩ S, (P x ↔ P y)) {a b : α} (ha : a ∈ S)
    (hb : b ∈ S) (hPa : P a) : P b := by
  classical
  have hf : ContinuousOn (fun x => decide (P x)) S := by
    intro x hx
    obtain ⟨U, hU, hUP⟩ := hloc x hx
    refine (tendsto_pure.2 ?_).mono_right (pure_le_nhds _)
    filter_upwards [inter_mem_nhdsWithin S hU] with y hy
    exact decide_eq_decide.2 (hUP y ⟨hy.2, hy.1⟩).symm
  have h := hS.constant hf ha hb
  simpa [hPa] using h.symm

/-! ## Survival on the half window -/

/-- **Forward survival on `[-1/2, -1/4)` of the point `x` of `R`**: in the restriction `R|J`,
`J = (-3/4, -1/4)`, every regular point over `x` survives in the regular part to every
`s ∈ [-1/2, -1/4)`. -/
def CentredLimitHalfForwardSurvives (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (x : R.flow.SpaceTime) : Prop :=
  ∀ (hJ : Ioo (-3 / 4 : ℝ) (-1 / 4) ⊆ R.times)
    (hcompat : ∀ c d : (R.flow.restrict hJ).RegularChart,
      c.toRegularPartChart.Compatible d.toRegularPartChart)
    (x' : (R.flow.restrict hJ).regularPart),
    (R.flow.restrictSpaceTimeEquiv hJ (x' : (R.flow.restrict hJ).SpaceTime)).val = x →
    ∀ s : ℝ, -1 / 2 ≤ s → s < -1 / 4 →
      s ∈ ((R.flow.restrict hJ).regularPartSpacetime ordConnected_Ioo
        halfRadiusWindow_nontrivial hcompat).survivalTimes x'

/-! ## The statements -/

/-- **P2: the half-radius chart at every point of the fiber component** (Bamler III lines
7139–7142). The binders of 7a-4 (`CentredLimitFiberFloorLimitStatement`): the Claim's `κ`, the
chart `c₀` through `x∞ = lim pᵢ`, the tie `κ'`, `y∞`, a chart `c` with `c(q, -1/2) = x∞`, and a
point `q'` of the component of `{y∞ = 0}` through `q`. Conclusion, that of 7a-5 at `q'`: a
regular chart `c'` of `R` passes through `c(q', -1/2)` at time `-1/2`, and its times contain
`(-3/4, -1/4)`.

*Why true (route).* Survival on `[-1/2, -1/4)` holds at `q` (P1 at the centres) and is open and
closed in the component (Theorem 9.58 at a uniform radius `r' < 1/2` at every floor limit); the
component is connected. Then 7a-5a and survival give `P(x'; 1/8, -10, 10)` unscathed in `R|J`,
realized as a chart. -/
def CentredLimitComponentForwardSurvivalStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = 4 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (e : ℕ → E ≃L[ℝ] EuclideanSpace ℝ (Fin 4))
    (y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ) (w : ∀ i, ℝ → (X i).data.M → ℝ≥0∞)
    (T₀ : ℕ → ℝ) (L : ℕ → ℝ≥0∞)
    (z : ∀ i, RegularTimeTwoScalarFiber (n := 2)
      (fun t => ((X i).data.S.base.metric t).transContinuousLinearEquiv (e i))
      (y i 0) (y i 1) (w i) (T₀ i) (L i))
    (p : ∀ i, (X i).data.M) (B : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (δ D : ℕ → ℝ)
    (h : CentredPastRows A X e y w T₀ L z p B δ D) (Y : ℝ) (hent : h.PoleEntropy Y)
    (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (h.limitRow Y hent) φ R o).flow) (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (h.limitRow Y hent) φ R C →
    ∀ κ : ℕ → ℕ, StrictMono κ → ∀ (c₀ : R.flow.RegularChart) (q₀ : c₀.Carrier)
      (hq₀ : (-1 / 2 : ℝ) ∈ c₀.times), c₀.dim = 4 → Ioo (-3 / 2 : ℝ) 0 ⊆ c₀.times →
    CentredLimitPointsConverge C κ (fun _ => -1 / 2) (fun n => p (φ (κ n)))
      (c₀.toSpaceTime (q₀, ⟨-1 / 2, hq₀⟩)) →
    ∀ κ' : ℕ → ℕ, StrictMono κ' → ∀ yfun : Fin 2 → R.flow.SpaceTime → ℝ,
    CentredLimitSplitTie C (κ ∘ κ') yfun →
    ∀ (c : R.flow.RegularChart) (hc : (-1 / 2 : ℝ) ∈ c.times),
      (-1 / 2 : ℝ) ∈ interior c.times → c.dim = 4 → ∀ q : c.Carrier,
      c.toSpaceTime (q, ⟨-1 / 2, hc⟩) = c₀.toSpaceTime (q₀, ⟨-1 / 2, hq₀⟩) →
      ∀ q' ∈ connectedComponentIn {q'' | ∀ a, yfun a (c.toSpaceTime (q'', ⟨-1 / 2, hc⟩)) = 0} q,
      ∃ (c' : R.flow.RegularChart) (q'' : c'.Carrier) (h₁ : (-1 / 2 : ℝ) ∈ c'.times),
        Ioo (-3 / 4 : ℝ) (-1 / 4) ⊆ c'.times ∧
          c'.toSpaceTime (q'', ⟨-1 / 2, h₁⟩) = c.toSpaceTime (q', ⟨-1 / 2, hc⟩)

/-- **The open-closed child: survival is locally constant on floor limits** (Bamler II
Theorem 9.58 with a uniform radius `r' < 1/2`). Along every `𝔽`-limit of the centred limit rows,
for a regular chart `c` of `R` with `-1/2` an interior chart time and dimension `4`, and a set
`K` of chart points each of which is (at time `-1/2`) a within-`C` limit, along some subsequence,
of row points `xᵢ` with `r_Rm(xᵢ, zᵢ) ≥ 1/2`: every `q₁ ∈ K` has a neighbourhood `U` such that
for `q₂ ∈ U ∩ K`, `c(q₁, -1/2)` survives on `[-1/2, -1/4)` iff `c(q₂, -1/2)` does.

*Why true (route).* 7a-5a (`centredLimitHalfRadiusSmoothNbhd`) at `q₁` and `q₂`. Take `U` the
chart points within slice distance `< 1/4` of `q₁`. Open: if `q₁` survives, its 9.58 heights are
full, `T' = r'²` for every `r' < 1/2`, so for `r' ∈ (1/4, 1/2)` every point of `B(x₁', r') ∋ x₂'`
survives to every `s < -1/2 + r'²`. Closed: if `q₁` dies at `s₁ < -1/4` and `q₂ ∈ U` survives,
then 7a-5a at `q₂` with `r' ∈ (1/4, 1/2)`, `r'² > s₁ + 1/2`, has full height, and
`x₁' ∈ B(x₂', r')` survives to `s₁`, a contradiction. Size: 250–400 (chart slice distance versus
slice balls of the regular part of `R|J`). -/
def CentredLimitComponentOpenClosedStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = 4 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (e : ℕ → E ≃L[ℝ] EuclideanSpace ℝ (Fin 4))
    (y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ) (w : ∀ i, ℝ → (X i).data.M → ℝ≥0∞)
    (T₀ : ℕ → ℝ) (L : ℕ → ℝ≥0∞)
    (z : ∀ i, RegularTimeTwoScalarFiber (n := 2)
      (fun t => ((X i).data.S.base.metric t).transContinuousLinearEquiv (e i))
      (y i 0) (y i 1) (w i) (T₀ i) (L i))
    (p : ∀ i, (X i).data.M) (B : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (δ D : ℕ → ℝ)
    (h : CentredPastRows A X e y w T₀ L z p B δ D) (Y : ℝ) (hent : h.PoleEntropy Y)
    (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (h.limitRow Y hent) φ R o).flow) (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (h.limitRow Y hent) φ R C →
    ∀ (c : R.flow.RegularChart) (hc : (-1 / 2 : ℝ) ∈ c.times),
      (-1 / 2 : ℝ) ∈ interior c.times → c.dim = 4 → ∀ K : Set c.Carrier,
    (∀ q ∈ K, ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ xs : ∀ n, (X (φ (σ n))).data.M,
      (∀ n, ENNReal.ofReal (1 / 2) ≤
        curvatureRadius (X (φ (σ n))).data.S (xs n) (z (φ (σ n))).time) ∧
      CentredLimitPointsConverge C σ (fun _ => -1 / 2) xs (c.toSpaceTime (q, ⟨-1 / 2, hc⟩))) →
    ∀ q₁ ∈ K, ∃ U ∈ 𝓝 q₁, ∀ q₂ ∈ U ∩ K,
      (CentredLimitHalfForwardSurvives R (c.toSpaceTime (q₁, ⟨-1 / 2, hc⟩)) ↔
        CentredLimitHalfForwardSurvives R (c.toSpaceTime (q₂, ⟨-1 / 2, hc⟩)))

/-! ## The glue -/

/-- **The half-radius chart from 7a-5a and survival** (the glue of
`centredLimitHalfRadiusChart_of_children`). If `x` has time `-1/2`, `x'` is the regular point
of `R|J` over it with the 9.58 heights of 7a-5a, and `x'` survives on `[-1/2, -1/4)`, then a
regular chart of `R` with times `⊇ (-3/4, -1/4)` passes through `x` at time `-1/2`. -/
theorem halfRadiusChart_of_heights_of_survival (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (x : R.flow.SpaceTime) (htx : (x.time : ℝ) = -1 / 2)
    (hJ : Ioo (-3 / 4 : ℝ) (-1 / 4) ⊆ R.times)
    (hcompat : ∀ c d : (R.flow.restrict hJ).RegularChart,
      c.toRegularPartChart.Compatible d.toRegularPartChart)
    (x' : (R.flow.restrict hJ).regularPart)
    (hx'eq : (R.flow.restrictSpaceTimeEquiv hJ (x' : (R.flow.restrict hJ).SpaceTime)).val = x)
    (hfin : ∀ r' : ℝ, 0 < r' → r' < 1 / 2 → ∃ T' : ℝ, 0 < T' ∧ T' ≤ r' ^ 2 ∧
        ((R.flow.restrict hJ).regularPartSpacetime ordConnected_Ioo halfRadiusWindow_nontrivial
          hcompat).IsOpenUnscathed x' r' (r' ^ 2) T' ∧
        (T' < r' ^ 2 → ((((x' : (R.flow.restrict hJ).SpaceTime).time : ℝ)) + T') ∉
          ((R.flow.restrict hJ).regularPartSpacetime ordConnected_Ioo halfRadiusWindow_nontrivial
            hcompat).survivalTimes x'))
    (hsurv : ∀ s : ℝ, -1 / 2 ≤ s → s < -1 / 4 →
      s ∈ ((R.flow.restrict hJ).regularPartSpacetime ordConnected_Ioo
        halfRadiusWindow_nontrivial hcompat).survivalTimes x') :
    ∃ (c' : R.flow.RegularChart) (q'' : c'.Carrier) (h₁ : (-1 / 2 : ℝ) ∈ c'.times),
      Ioo (-3 / 4 : ℝ) (-1 / 4) ⊆ c'.times ∧ c'.toSpaceTime (q'', ⟨-1 / 2, h₁⟩) = x := by
  set SJ := (R.flow.restrict hJ).regularPartSpacetime ordConnected_Ioo
    halfRadiusWindow_nontrivial hcompat with hSJ
  have htime : (((x' : (R.flow.restrict hJ).SpaceTime).time : ℝ)) = -1 / 2 := by
    have h1 : (((R.flow.restrictSpaceTimeEquiv hJ
        (x' : (R.flow.restrict hJ).SpaceTime)).val.time : ℝ)) = (x.time : ℝ) :=
      congrArg (fun v : R.flow.SpaceTime => (v.time : ℝ)) hx'eq
    exact h1.trans htx
  have hSt : SJ.time x' = -1 / 2 := htime
  have hfull : ∀ r' : ℝ, 0 < r' → r' < 1 / 2 → SJ.IsOpenUnscathed x' r' (r' ^ 2) (r' ^ 2) := by
    intro r' hr' hr'2
    obtain ⟨T', hT', hTr, hU, hd⟩ := hfin r' hr' hr'2
    rcases hTr.lt_or_eq with hlt | heq
    · exfalso
      have hr2 : r' ^ 2 < 1 / 4 := by nlinarith
      exact hd hlt (hsurv _ (by rw [htime]; linarith) (by rw [htime]; linarith))
    · exact heq ▸ hU
  have hU : SJ.IsUnscathed x' (1 / 8) 10 10 := by
    refine ⟨(hfull (1 / 4) (by norm_num) (by norm_num)).1 (1 / 8) (by norm_num), ?_⟩
    intro q hq s hs
    have hsJ : s ∈ Ioo (-3 / 4 : ℝ) (-1 / 4) := hs.2
    set d : ℝ := |s + 1 / 2| with hd
    have hd1 : d < 1 / 4 := by
      rw [hd, abs_lt]
      constructor <;> linarith [hsJ.1, hsJ.2]
    set ρ : ℝ := (d + 1 / 4) / 2 with hρ
    have hρ0 : 0 ≤ ρ := by positivity
    have hsq : Real.sqrt ρ ^ 2 = ρ := Real.sq_sqrt hρ0
    have hr8 : 1 / 8 < Real.sqrt ρ := by
      rw [Real.lt_sqrt (by norm_num)]
      linarith [abs_nonneg (s + 1 / 2)]
    have hr2 : Real.sqrt ρ < 1 / 2 := by
      rw [Real.sqrt_lt' (by norm_num)]
      linarith
    have hH := hfull (Real.sqrt ρ) (by linarith) hr2
    refine hH.2 q (SJ.sliceBall_mono x' hr8.le hq) ⟨?_, hsJ⟩
    rw [hsq, hSt]
    have hs1 : -(s + 1 / 2) ≤ d := neg_le_abs _
    have hs2 : s + 1 / 2 ≤ d := le_abs_self _
    constructor <;> linarith
  obtain ⟨c, q, ht, hwin, heq⟩ := exists_regularChart_of_isUnscathed_restrict_Ioo R.flow
    (by norm_num) (by norm_num) hJ hcompat x' (by norm_num) hU
  have hq : (-1 / 2 : ℝ) ∈ c.times := by
    rw [← htime]
    exact ht
  refine ⟨c, q, hq, hwin, ?_⟩
  refine Eq.trans ?_ (heq.trans hx'eq)
  exact congrArg (fun s' => c.toSpaceTime (q, s')) (Subtype.ext htime.symm)

/-- **The P1 centre corollary at the half radius** (`r = 1/2`, `t₀ = -1/2`, `b = -1/4`): the
limit of the centres along `κ` survives on `[-1/2, -1/4)`. -/
theorem centredLimitHalfForwardSurvives_centre
    (hP1 : CentredLimitForwardSurvivalCentreStatement.{u} E) [NeZero (Module.finrank ℝ E)]
    (hdim : Module.finrank ℝ E = 4) {A : ℝ} {X : ℕ → ClosedUnitRicciSource.{u} E}
    {e : ℕ → E ≃L[ℝ] EuclideanSpace ℝ (Fin 4)}
    {y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ} {w : ∀ i, ℝ → (X i).data.M → ℝ≥0∞}
    {T₀ : ℕ → ℝ} {L : ℕ → ℝ≥0∞}
    {z : ∀ i, RegularTimeTwoScalarFiber (n := 2)
      (fun t => ((X i).data.S.base.metric t).transContinuousLinearEquiv (e i))
      (y i 0) (y i 1) (w i) (T₀ i) (L i)}
    {p : ∀ i, (X i).data.M} {B : ℕ → Matrix (Fin 2) (Fin 2) ℝ} {δ D : ℕ → ℝ}
    (h : CentredPastRows A X e y w T₀ L z p B δ D) {Y : ℝ} (hent : h.PoleEntropy Y)
    {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (h.limitRow Y hent) φ R o).flow) (Iic (0 : ℝ))}
    (hlim : IsLimitRowSlabLimit (h.limitRow Y hent) φ R C) {κ : ℕ → ℕ} (hκ : StrictMono κ)
    {x : R.flow.SpaceTime}
    (hx : CentredLimitPointsConverge C κ (fun _ => -1 / 2) (fun n => p (φ (κ n))) x) :
    CentredLimitHalfForwardSurvives R x := by
  have hrad : ∀ n, ENNReal.ofReal (1 / 2) ≤ curvatureRadius (X (φ (κ n))).data.S (p (φ (κ n)))
      ((z (φ (κ n))).time + 1 / 2 + -1 / 2) := by
    intro n
    have e1 : (z (φ (κ n))).time + 1 / 2 + -1 / 2 = (z (φ (κ n))).time := by ring
    rw [e1]
    exact (ENNReal.ofReal_le_ofReal (by norm_num)).trans (h.radius (φ (κ n)))
  have key : ∀ a : ℝ, ∀ ha : a = -1 / 2 - (1 / 2) ^ 2,
      ∀ (hJ : Ioo a (-1 / 4) ⊆ R.times)
        (hcompat : ∀ c d : (R.flow.restrict hJ).RegularChart,
          c.toRegularPartChart.Compatible d.toRegularPartChart)
        (x' : (R.flow.restrict hJ).regularPart),
        (R.flow.restrictSpaceTimeEquiv hJ (x' : (R.flow.restrict hJ).SpaceTime)).val = x →
        ∀ s : ℝ, -1 / 2 ≤ s → s < -1 / 4 →
          s ∈ ((R.flow.restrict hJ).regularPartSpacetime ordConnected_Ioo
            (Ioo_nontrivial_of_lt (show a < -1 / 4 by rw [ha]; norm_num)) hcompat).survivalTimes
              x' := by
    intro a ha
    subst ha
    exact hP1 hdim (1 / 2) (-1 / 2) (-1 / 4) (by norm_num) (by norm_num) (by norm_num) A X e y w
      T₀ L z p B δ D h Y hent φ R C hlim κ hκ hrad x hx
  exact key (-3 / 4) (by norm_num)

/-! ## The assembly -/

/-- **P2 over its children** (see the module docstring). Survival holds at `q` (the P1 centre
corollary, `c(q, -1/2) = c₀(q₀, -1/2) = lim pᵢ`), is locally constant on the component (the
open-closed child, each point a floor limit by 7a-4), hence holds at `q'` by connectedness; then
7a-5a at the floor sequence of `q'` and the glue give the chart. -/
theorem centredLimitComponentForwardSurvival_of_children
    (hfloor : CentredLimitFiberFloorLimitStatement.{u} E)
    (hP1 : CentredLimitForwardSurvivalCentreStatement.{u} E)
    (hOC : CentredLimitComponentOpenClosedStatement.{u} E) :
    CentredLimitComponentForwardSurvivalStatement.{u} E := by
  intro _ hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim κ hκ c₀ q₀ hq₀ hc₀d hc₀t hconv
    κ' hκ' yfun hT c hc hint hcd q hx q' hq'
  set Kc := connectedComponentIn {q'' | ∀ a, yfun a (c.toSpaceTime (q'', ⟨-1 / 2, hc⟩)) = 0} q
    with hKc
  have hfl : ∀ q₂ ∈ Kc, ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ xs : ∀ n, (X (φ (σ n))).data.M,
      (∀ n, ENNReal.ofReal (1 / 2) ≤
        curvatureRadius (X (φ (σ n))).data.S (xs n) (z (φ (σ n))).time) ∧
      CentredLimitPointsConverge C σ (fun _ => -1 / 2) xs (c.toSpaceTime (q₂, ⟨-1 / 2, hc⟩)) := by
    intro q₂ hq₂
    obtain ⟨κ'', hκ'', xs, hrad, hxs⟩ :=
      hfloor hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim κ hκ c₀ q₀ hq₀ hc₀d hc₀t hconv
        κ' hκ' yfun hT c hc hint hcd q hx q₂ hq₂
    exact ⟨κ ∘ κ' ∘ κ'', hκ.comp (hκ'.comp hκ''), xs, hrad, hxs⟩
  have hqK : q ∈ Kc :=
    mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨q', hq'⟩)
  have hsq : CentredLimitHalfForwardSurvives R (c.toSpaceTime (q, ⟨-1 / 2, hc⟩)) := by
    rw [hx]
    exact centredLimitHalfForwardSurvives_centre hP1 hdim h hent hlim hκ hconv
  have hsq' : CentredLimitHalfForwardSurvives R (c.toSpaceTime (q', ⟨-1 / 2, hc⟩)) :=
    isPreconnected_prop_of_locally_iff isPreconnected_connectedComponentIn
      (fun q₂ => CentredLimitHalfForwardSurvives R (c.toSpaceTime (q₂, ⟨-1 / 2, hc⟩)))
      (hOC hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim c hc hint hcd Kc hfl) hqK hq' hsq
  obtain ⟨σ, hσ, xs, hrad, hxs⟩ := hfl q' hq'
  have hR : R.times = Iic 0 := hlim.2.1
  have hJ : Ioo (-3 / 4 : ℝ) (-1 / 4) ⊆ R.times := by
    rw [hR]
    intro r hr
    exact (show r ≤ 0 by linarith [hr.2])
  have hcompat := restrict_regularCharts_compatible R.flow
    (hlim.2.2.2.1 (Iic 0) subset_rfl).concentrated hJ
  obtain ⟨x', hx'eq, hfin⟩ := centredLimitHalfRadiusSmoothNbhd hdim A X e y w T₀ L z p B δ D h Y
    hent φ R C hlim σ hσ xs hrad _ hxs hJ hcompat
  exact halfRadiusChart_of_heights_of_survival R _ (centredLimitPointsConverge_time hxs) hJ
    hcompat x' hx'eq hfin (hsq' hJ hcompat x' hx'eq)

end RicciFlow.Bamler.Structure
