/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitComponentForwardSurvival
import RicciFlow.Bamler.Structure.CentredLimitCentreChartProof

/-! # Forward survival of the limit of the centres, at the radius the rows give

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, lines
7112–7118 (the Claim: `HKCenterConstantRmBound` and `SYNConvParabNbhd`) and 7139–7142; Bamler II
(`synthflow31-arxiv-2.tex`) `Thm_conv_parab_nbhd` = Theorem 9.58 (l.6202–6215).

*Why this node.* The general P1 child `CentredLimitForwardDensityFloorStatement` asks a kernel
lower bound at distance `K` from the pole, which fails in general (Bamler I HK08 l.279–292, the
neckpinch). Both consumers need only the centre case `xᵢ = pᵢ`, `t₀ = -1/2`, at a radius
`r ≤ 1`, where the radius hypothesis is the field `CentredPastRows.radius`
(`r_Rm(pᵢ, zᵢ) ≥ 1`):
- Lane A (`CentredLimitCentreUnscathedStatement`, forward half): `r = 1`, `b = 0`, window
  `J = (-3/2, 0)`; see `centredLimitCentreForwardSurvival_centreWindow`;
- P2 (`CentredLimitComponentForwardSurvivalStatement`): `r = 1/2`, `b = -1/4`, window
  `J = (-3/4, -1/4)`; see `centredLimitComponentForwardSurvival_of_centre`.

## Main results

- `CentredLimitCentreForwardSurvivalStatement`: the frozen statement.
- `centredLimitCentreForwardSurvival_of_centreStatement`: the P1 centre corollary implies it.
- `centredLimitCentreForwardSurvival_centreWindow`: Lane A's binding, `J = (-3/2, 0)`.
- `centredLimitHalfForwardSurvives_of_centre`, `centredLimitComponentForwardSurvival_of_centre`:
  P2 over 7a-4, this statement and the open-closed child.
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

/-- **Forward survival of the limit of the centres on `[-1/2, b)`** (Bamler III lines
7112–7118, 7139–7142). Along every `𝔽`-limit `(φ, R, C)` of the centred limit rows, every
subsequence `κ` and every within-`C` limit `x` at shifted time `-1/2` of the centres `pᵢ`
(row time `zᵢ`): for a radius `0 < r ≤ 1` and `-1/2 < b ≤ -1/2 + r²`, in the restriction
`R|J`, `J = (-1/2 - r², b)`, every regular point `x'` over `x` survives in the regular part to
every `s ∈ [-1/2, b)`. The radius bound `r_Rm(pᵢ, zᵢ) ≥ 1 ≥ r` is the field
`CentredPastRows.radius`, so no radius hypothesis is taken. (`b > 0` makes `hJ` false, since
`R.times = Iic 0`.)

*Why true (route).* Row floor: the pole kernel `K(pᵢ, zᵢ + 1/2; pᵢ, t)` is `≥ c > 0` on the
forward window `t ∈ [zᵢ, zᵢ + 1/2 + s₁]`, `s₁ < 0` (on-diagonal lower bound under a curvature
bound near `pᵢ`). Limit: the worldline points `x'(t)` are within-`C` limits of `(pᵢ, zᵢ + 1/2 +
t)` and the density pass carries the floor to `v^∞`. Death: Theorem 9.58 (b) makes `v^∞`
arbitrarily small along `x'` before a death time, contradicting the floor. -/
def CentredLimitCentreForwardSurvivalStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = 4 →
  ∀ (r b : ℝ) (hr : 0 < r), r ≤ 1 → ∀ (htb : (-1 / 2 : ℝ) < b), b ≤ -1 / 2 + r ^ 2 →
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
    ∀ κ : ℕ → ℕ, StrictMono κ → ∀ x : R.flow.SpaceTime,
    CentredLimitPointsConverge C κ (fun _ => -1 / 2) (fun n => p (φ (κ n))) x →
    ∀ (hJ : Ioo (-1 / 2 - r ^ 2) b ⊆ R.times)
      (hcompat : ∀ c d : (R.flow.restrict hJ).RegularChart,
        c.toRegularPartChart.Compatible d.toRegularPartChart)
      (x' : (R.flow.restrict hJ).regularPart),
      (R.flow.restrictSpaceTimeEquiv hJ (x' : (R.flow.restrict hJ).SpaceTime)).val = x →
      ∀ s : ℝ, -1 / 2 ≤ s → s < b →
        s ∈ ((R.flow.restrict hJ).regularPartSpacetime ordConnected_Ioo
          (Ioo_nontrivial_of_lt (forwardWindow_lt hr htb)) hcompat).survivalTimes x'

/-- **The P1 centre corollary implies the frozen statement** (`t₀ = -1/2`; the radius
hypothesis from `CentredPastRows.radius`). So this node asks no more than P1's centre case. -/
theorem centredLimitCentreForwardSurvival_of_centreStatement
    (hP1 : CentredLimitForwardSurvivalCentreStatement.{u} E) :
    CentredLimitCentreForwardSurvivalStatement.{u} E := by
  intro _ hdim r b hr hr1 htb hb A X e y w T₀ L z p B δ D h Y hent φ R C hlim κ hκ x hx
  have hrad : ∀ n, ENNReal.ofReal r ≤ curvatureRadius (X (φ (κ n))).data.S (p (φ (κ n)))
      ((z (φ (κ n))).time + 1 / 2 + -1 / 2) := by
    intro n
    have e1 : (z (φ (κ n))).time + 1 / 2 + -1 / 2 = (z (φ (κ n))).time := by ring
    rw [e1]
    exact (ENNReal.ofReal_le_ofReal hr1).trans (h.radius (φ (κ n)))
  exact hP1 hdim r (-1 / 2) b hr htb hb A X e y w T₀ L z p B δ D h Y hent φ R C hlim κ hκ hrad
    x hx

/-- **Lane A's binding** (`r = 1`, `b = 0`): on the centre window `J = (-3/2, 0)` of
`CentredLimitCentreUnscathedStatement`, every regular point over the limit of the centres
survives to every `s ∈ [-1/2, 0)`. -/
theorem centredLimitCentreForwardSurvival_centreWindow
    (hFS : CentredLimitCentreForwardSurvivalStatement.{u} E) [NeZero (Module.finrank ℝ E)]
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
    (hx : CentredLimitPointsConverge C κ (fun _ => -1 / 2) (fun n => p (φ (κ n))) x)
    (hJ : Ioo (-3 / 2 : ℝ) 0 ⊆ R.times)
    (hcompat : ∀ c d : (R.flow.restrict hJ).RegularChart,
      c.toRegularPartChart.Compatible d.toRegularPartChart)
    (x' : (R.flow.restrict hJ).regularPart)
    (hx' : (R.flow.restrictSpaceTimeEquiv hJ (x' : (R.flow.restrict hJ).SpaceTime)).val = x)
    (s : ℝ) (hs : -1 / 2 ≤ s) (hsb : s < 0) :
    s ∈ ((R.flow.restrict hJ).regularPartSpacetime ordConnected_Ioo centreWindow_nontrivial
      hcompat).survivalTimes x' := by
  have key : ∀ a : ℝ, ∀ ha : a = -1 / 2 - (1 : ℝ) ^ 2,
      ∀ (hJ : Ioo a 0 ⊆ R.times)
        (hcompat : ∀ c d : (R.flow.restrict hJ).RegularChart,
          c.toRegularPartChart.Compatible d.toRegularPartChart)
        (x' : (R.flow.restrict hJ).regularPart),
        (R.flow.restrictSpaceTimeEquiv hJ (x' : (R.flow.restrict hJ).SpaceTime)).val = x →
        ∀ s : ℝ, -1 / 2 ≤ s → s < 0 →
          s ∈ ((R.flow.restrict hJ).regularPartSpacetime ordConnected_Ioo
            (Ioo_nontrivial_of_lt (show a < 0 by rw [ha]; norm_num)) hcompat).survivalTimes
              x' := by
    intro a ha
    subst ha
    exact hFS hdim 1 0 (by norm_num) le_rfl (by norm_num) (by norm_num) A X e y w T₀ L z p B δ
      D h Y hent φ R C hlim κ hκ x hx
  exact key (-3 / 2) (by norm_num) hJ hcompat x' hx' s hs hsb

/-- **The half-radius survival of P2 from the frozen statement** (`r = 1/2`, `b = -1/4`). -/
theorem centredLimitHalfForwardSurvives_of_centre
    (hFS : CentredLimitCentreForwardSurvivalStatement.{u} E) [NeZero (Module.finrank ℝ E)]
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
  have key : ∀ a : ℝ, ∀ ha : a = -1 / 2 - (1 / 2 : ℝ) ^ 2,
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
    exact hFS hdim (1 / 2) (-1 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num) A X e
      y w T₀ L z p B δ D h Y hent φ R C hlim κ hκ x hx
  exact key (-3 / 4) (by norm_num)

/-- **P2 over 7a-4, the frozen statement and the open-closed child** (the assembly of
`centredLimitComponentForwardSurvival_of_children`, with the survival at the centre from
`CentredLimitCentreForwardSurvivalStatement`). -/
theorem centredLimitComponentForwardSurvival_of_centre
    (hfloor : CentredLimitFiberFloorLimitStatement.{u} E)
    (hFS : CentredLimitCentreForwardSurvivalStatement.{u} E)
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
    exact centredLimitHalfForwardSurvives_of_centre hFS hdim h hent hlim hκ hconv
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
