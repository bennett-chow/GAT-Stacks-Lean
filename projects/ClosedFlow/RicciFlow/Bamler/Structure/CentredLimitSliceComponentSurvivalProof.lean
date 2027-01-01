/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitFiberTubeChildren
import RicciFlow.Bamler.Structure.CentredLimitComponentForwardSurvival

/-! # Child 7a-3(i-c) from Lane C's component statement P2

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, line 7142
("hence a uniform `ρ`"); Bamler II `synthflow31-arxiv-2.tex`, `Thm_conv_parab_nbhd` = Theorem 9.58.

The frozen A child `CentredLimitSliceComponentSurvivalStatement` (7a-3(i-c),
`CentredLimitFiberTubeChildren.lean`) is derived here from Lane C's
`CentredLimitComponentForwardSurvivalStatement` (P2), so that A does not redo C's open-closed
argument: `centredLimitSliceComponentSurvival_of_component`, with `ρ = 1/8`.

## What P2 gives and what the child asks

P2 gives, at every point `q'` of the fiber component *in one regular chart `c` through `x∞`*, a
chart `c'` through `c(q', -1/2)` with `(-3/4, -1/4) ⊆ c'.times`. The child asks, for the
component `Σ⁰∞` *in the slice manifold `N = SliceManifold R.flow (-1/2) 4`*, for one `ρ`, the
relative compactness of the `ρ`-balls of `N` about `Σ⁰∞`, and charts at every point within `ρ`.
Two differences remain, each a named child:

* the chart component versus the slice component: `CentredLimitSliceComponentChartCoverStatement`
  (rows; the flow box over a finite chart cover of a path in `Σ⁰∞`, the first half of the route
  of the floor child `CentredLimitSliceFiberFloorStatement`);
* P2's conclusion carries no radius: `SliceHalfRadiusBallChartStatement` (generic metric flow;
  P2's chart gives forward survival in `R|J`, 7a-5a's heights become full, and the unscathed
  `P(x'; r', -r'², r'²)` of `R|J`, `r' < 1/2`, is read in `N`).

The uniformity in `ρ` is not an extra assumption: the floor hypothesis of the child gives the
row radius `≥ 1/2` at every point of `Σ⁰∞`, so 7a-5a (`centredLimitHalfRadiusSmoothNbhd`,
proved) has the same radii `r' < 1/2` at every point.

No binder here is `hCharts`, Prop 17.3, a Cor 17.2 frontier, `Unif`, `hOther`, a Nash transfer,
`prop161_frontier`, `cor162_canonical_frontier`, `NoncollapsedRFLimit*`, `ℛ = ℛ*`,
`Box210NullEvery`, fixed-time nullity, a 15.80 Gen file or `hBoot`; neither 7a-5
(`CentredLimitHalfRadiusChartStatement`) nor single-point forward survival nor P1 Dist is used.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry TopologicalSpace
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

/-! ## The children -/

/-- **Child 7a-3(i-c-1): the slice component lies in one chart component through `x∞`**
(Bamler III arXiv:2009.03243v2 `RF-30-arxiv-2.tex` line 7142; journal Theorem 9.12(a) for the
flow box). With the binders of 7a-3 and the point `s₀` of `N = SliceManifold R.flow (-1/2) 4`
over `x∞`, every point `x'` of the component `Σ⁰∞` through `s₀` of `{y∞ ∘ val = 0}` is
`c(q', -1/2)` for a regular chart `c` of dimension `4` with `-1/2` an interior chart time, through
`x∞ = c(q, -1/2)`, with `q'` in the component through `q` of the chart fiber. This is exactly the
input of P2 (`CentredLimitComponentForwardSurvivalStatement`).

*Route.* The first half of the route of `CentredLimitSliceFiberFloorStatement`. `y∞ ∘ val` is
smooth on `N` with orthonormal gradients (the tie, 7a-2 and `SliceSplitIdentitiesStatement`, as in
`centredLimitFiberTube_of_children`), so `Σ⁰∞` is a component of a regular level, a connected
submanifold, and `RegularLevelSmoothPathStatement` joins `s₀` to `x'` by a path `γ` in the level.
The compact `γ([0, 1])` is covered by finitely many slice-chart images with `-1/2 ∈ openTimes`;
their union `S'` is open in `N` and every point lies on a chart over the common window
`(-1/2 - ε, -1/2 + ε)`. The flow box over `S'` (`exists_regularChart_of_sliceOpens_fiber`'s
construction, `RegularChart.flowBox`) has `c(q'', -1/2) = q''`, so `γ([0, 1])` is a connected
subset of the chart fiber through `s₀`. Size: 250–380 (shared with the floor child).

*Refute verdict.* Not vacuous (flat rows: `Σ⁰∞ = ℝ² × {0}`, `c` the static chart of `ℝ⁴`).
The regularity of the level is essential (a component of a non-regular closed set need not be
path-connected) and is supplied by the tie, a binder. Junk: `y∞` is read only at chart points
with `-1/2` interior, where the tie pins it. Quantifier order: `c`, `q`, `q'` depend on `x'`. -/
def CentredLimitSliceComponentChartCoverStatement (E : Type uE) [NormedAddCommGroup E]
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
    ∀ s₀ : SliceManifold R.flow (-1 / 2) 4,
      ((s₀ : R.flow.regularPart) : R.flow.SpaceTime) = c₀.toSpaceTime (q₀, ⟨-1 / 2, hq₀⟩) →
    ∀ x' ∈ connectedComponentIn
        {z' : SliceManifold R.flow (-1 / 2) 4 |
          ∀ a, yfun a ((z' : R.flow.regularPart) : R.flow.SpaceTime) = 0} s₀,
      ∃ (c : R.flow.RegularChart) (hc : (-1 / 2 : ℝ) ∈ c.times),
        (-1 / 2 : ℝ) ∈ interior c.times ∧ c.dim = 4 ∧ ∃ q : c.Carrier,
          c.toSpaceTime (q, ⟨-1 / 2, hc⟩) = c₀.toSpaceTime (q₀, ⟨-1 / 2, hq₀⟩) ∧
          ∃ q' ∈ connectedComponentIn
              {q'' | ∀ a, yfun a (c.toSpaceTime (q'', ⟨-1 / 2, hc⟩)) = 0} q,
            c.toSpaceTime (q', ⟨-1 / 2, hc⟩) = ((x' : R.flow.regularPart) : R.flow.SpaceTime)

/-- **Child 7a-3(i-c-2): a surviving half-radius point has a uniform slice ball** (generic metric
flow; Bamler II `synthflow31-arxiv-2.tex` Definition 9.6 and Theorem 9.58 read in the slice
manifold; journal Theorem 9.12(a)). Let `F` be `H`-concentrated over an order-connected `I ⊇ J`,
`J = (-3/4, -1/4)`, `x` a point of `N = SliceManifold F (-1/2) 4`, and `x'` the regular point of
`F|J` over `x` with the heights of 7a-5a (`CentredLimitHalfRadiusSmoothNbhdStatement`): for every
`r' ∈ (0, 1/2)`, `P°(x'; r', -r'², T')` unscathed in `F|J`, and death at `-1/2 + T'` if
`T' < r'²`. If a regular chart of `F` through `x` has times `⊇ J`, then the closed `1/8`-ball
of `N` about `x` is compact, and every point of `N` within `1/8` of `x` lies at time `-1/2` on a
regular chart of `F` whose times contain `J`.

*Route.* The chart through `x` gives survival of `x'` in `F|J` on `[-1/2, -1/4)`
(`RegularChart.restrictFlowTime`, `survivesTo_chart_of_mem_times`), so death is excluded and the
heights are full, `T' = r'²` (the `hfull` step of `halfRadiusChart_of_heights_of_survival`).
Distances: the chain distance of `F|J` at `-1/2` is at most `d_N`
(`SliceManifold.sliceEDist_eq_riemannianEDistOf` for `F`, charts of `F` restrict to `F|J`), so
`B_N(x, 3/16)` lies over `B(x', 3/16)`, whose closure is compact (`r' = 1/4`); the slice maps are
open embeddings, so the closed `1/8`-ball of `N` is compact. For `d_N(x, z') < 1/8`, the point
`z''` of `F|J` over `z'` has `B(z'', 1/8) ⊆ B(x', D')`, `D' < 1/4`, so `P(z''; 1/8, -10, 10)` is
unscathed in `F|J` (full heights with `r' ↗ 1/2` give survival on all of `J`), and
`exists_regularChart_of_isUnscathed_restrict_Ioo` gives the chart. Size: 300–400; next split if
needed: (a) the distance and compactness transfer from `F|J` to `N`; (b) survival from a chart.

*Refute verdict.* Not vacuous (static flat `ℝ⁴`: every ball is compact, every chart is
`ℝ⁴ × (-∞, 0]`). Concentration and order-connectedness keep the slice structures of `F` and `F|J`
compatible (without them `N`'s metric is chart-dependent junk). The chart hypothesis is
necessary: 7a-5a alone allows death (Bamler II Example l.6217–6225), and then points near `x` need
not survive to `-1/4`. Junk: the radius `1/8 < 1/4` keeps closures inside the unscathed ball.
Quantifier order: the radius is the fixed `1/8`, independent of `x`. -/
def SliceHalfRadiusBallChartStatement : Prop :=
  ∀ {I : Set ℝ} (F : MetricFlow.{u} I) {H : ℝ≥0}, F.IsHConcentrated H → I.OrdConnected →
  ∀ (hJ : Ioo (-3 / 4 : ℝ) (-1 / 4) ⊆ I)
    (hcompat : ∀ c d : (F.restrict hJ).RegularChart,
      c.toRegularPartChart.Compatible d.toRegularPartChart)
    (x : SliceManifold F (-1 / 2) 4) (x' : (F.restrict hJ).regularPart),
    (F.restrictSpaceTimeEquiv hJ (x' : (F.restrict hJ).SpaceTime)).val =
      ((x : F.regularPart) : F.SpaceTime) →
    (∀ r' : ℝ, 0 < r' → r' < 1 / 2 → ∃ T' : ℝ, 0 < T' ∧ T' ≤ r' ^ 2 ∧
      ((F.restrict hJ).regularPartSpacetime ordConnected_Ioo halfRadiusWindow_nontrivial
        hcompat).IsOpenUnscathed x' r' (r' ^ 2) T' ∧
      (T' < r' ^ 2 → ((((x' : (F.restrict hJ).SpaceTime).time : ℝ)) + T') ∉
        ((F.restrict hJ).regularPartSpacetime ordConnected_Ioo halfRadiusWindow_nontrivial
          hcompat).survivalTimes x')) →
    (∃ (c' : F.RegularChart) (b : c'.Carrier) (h₁ : (-1 / 2 : ℝ) ∈ c'.times),
      Ioo (-3 / 4 : ℝ) (-1 / 4) ⊆ c'.times ∧
        c'.toSpaceTime (b, ⟨-1 / 2, h₁⟩) = ((x : F.regularPart) : F.SpaceTime)) →
    IsCompact (closure (riemannianBallOf (SliceManifold.metric F (-1 / 2) 4) x (1 / 8))) ∧
    ∀ z' : SliceManifold F (-1 / 2) 4,
      riemannianEDistOf (SliceManifold.metric F (-1 / 2) 4) x z' < ENNReal.ofReal (1 / 8) →
      ∃ (c' : F.RegularChart) (b : c'.Carrier) (h₁ : (-1 / 2 : ℝ) ∈ c'.times),
        Ioo (-3 / 4 : ℝ) (-1 / 4) ⊆ c'.times ∧
          c'.toSpaceTime (b, ⟨-1 / 2, h₁⟩) = ((z' : F.regularPart) : F.SpaceTime)

/-! ## The derivation -/

/-- **Child 7a-3(i-c) from P2**, with `ρ = 1/8`. For `x' ∈ Σ⁰∞`: child (i-c-1) places `x'` in the
fiber component of a chart through `x∞`; P2 gives a chart through `x'` over `(-3/4, -1/4)`; the
floor hypothesis gives row points of radius `≥ 1/2` converging to `x'`, so 7a-5a
(`centredLimitHalfRadiusSmoothNbhd`) gives the heights in `R|J`; child (i-c-2) turns these into the
compact `1/8`-ball and the charts within `1/8`, whose window `(-3/4, -1/4)` contains
`(-1/2 - 1/64, -1/2 + 1/64)`. -/
theorem centredLimitSliceComponentSurvival_of_component
    (hP2 : CentredLimitComponentForwardSurvivalStatement.{u} E)
    (hcov : CentredLimitSliceComponentChartCoverStatement.{u} E)
    (hball : SliceHalfRadiusBallChartStatement.{u}) :
    CentredLimitSliceComponentSurvivalStatement.{u} E := by
  intro _ hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim κ hκ c₀ q₀ hq₀ hc₀d hc₀t hconv
    κ' hκ' yfun hT s₀ hs₀ hfloor
  have hR : R.times = Iic 0 := hlim.2.1
  obtain ⟨hI, -, -⟩ := iic_zero_window_facts hR
  have hJ : Ioo (-3 / 4 : ℝ) (-1 / 4) ⊆ R.times := by
    rw [hR]
    intro r hr
    exact (show r ≤ 0 by linarith [hr.2])
  have hconc := (hlim.2.2.2.1 (Iic 0) subset_rfl).concentrated
  have hcompat := restrict_regularCharts_compatible R.flow hconc hJ
  have key : ∀ x' ∈ connectedComponentIn
      {z' : SliceManifold R.flow (-1 / 2) 4 |
        ∀ a, yfun a ((z' : R.flow.regularPart) : R.flow.SpaceTime) = 0} s₀,
      IsCompact (closure (riemannianBallOf (SliceManifold.metric R.flow (-1 / 2) 4) x'
        (1 / 8))) ∧
      ∀ z' : SliceManifold R.flow (-1 / 2) 4,
        riemannianEDistOf (SliceManifold.metric R.flow (-1 / 2) 4) x' z' <
          ENNReal.ofReal (1 / 8) →
        ∃ (c' : R.flow.RegularChart) (b : c'.Carrier) (h₁ : (-1 / 2 : ℝ) ∈ c'.times),
          Ioo (-3 / 4 : ℝ) (-1 / 4) ⊆ c'.times ∧
            c'.toSpaceTime (b, ⟨-1 / 2, h₁⟩) =
              ((z' : R.flow.regularPart) : R.flow.SpaceTime) := by
    intro x' hx'
    obtain ⟨c, hc, hint, hcd, q, hq, q', hq', hq'x⟩ :=
      hcov hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim κ hκ c₀ q₀ hq₀ hc₀d hc₀t hconv
        κ' hκ' yfun hT s₀ hs₀ x' hx'
    obtain ⟨c', b, h₁, hw, he⟩ :=
      hP2 hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim κ hκ c₀ q₀ hq₀ hc₀d hc₀t hconv
        κ' hκ' yfun hT c hc hint hcd q hq q' hq'
    obtain ⟨κ'', hκ'', xs, hrad, hxs⟩ := hfloor x' hx'
    obtain ⟨x'', hx''eq, hfin⟩ := centredLimitHalfRadiusSmoothNbhd hdim A X e y w T₀ L z p B δ
      D h Y hent φ R C hlim (κ ∘ κ' ∘ κ'') (hκ.comp (hκ'.comp hκ'')) xs hrad _ hxs hJ hcompat
    exact hball R.flow hconc hI hJ hcompat x' x'' hx''eq hfin ⟨c', b, h₁, hw, he.trans hq'x⟩
  have hwin : Ioo (-1 / 2 - (1 / 8 : ℝ) ^ 2) (-1 / 2 + (1 / 8) ^ 2) ⊆
      Ioo (-3 / 4 : ℝ) (-1 / 4) := by
    intro r hr
    constructor <;> nlinarith [hr.1, hr.2]
  refine ⟨1 / 8, by norm_num, by norm_num, fun x' hx' => (key x' hx').1, ?_⟩
  rintro z' ⟨x', hx', hd⟩
  obtain ⟨c', b, h₁, hw, he⟩ := (key x' hx').2 z' hd
  exact ⟨c', b, h₁, hwin.trans hw, he⟩

end RicciFlow.Bamler.Structure
