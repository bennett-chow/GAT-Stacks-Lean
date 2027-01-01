/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitSliceComponentSurvivalProof

/-! # Children of child 7a-3(i-c-2), a surviving half-radius point has a uniform slice ball

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, line 7142;
Bamler II `synthflow31-arxiv-2.tex`, Definition 9.6 and Theorem 9.58.

The frozen `SliceHalfRadiusBallChartStatement` (`CentredLimitSliceComponentSurvivalProof.lean`)
is closed by `sliceHalfRadiusBallChart_of_children`, following the split suggested in its
docstring ((b) survival from a chart; (a) the transfer to the slice manifold, itself in two):

* `SliceHalfRadiusChartSurvivalStatement`: a chart of `F` through `x` with times `⊇ J` makes the
  regular point `x'` of `F|J` survive to every `t(x') + T'`, `0 ≤ T' < 1/4`;
* `SliceFullHeightBallCompactStatement`: full heights `T' = r'²` for all `r' < 1/2` give the
  compact closure of the `1/8`-ball of `N = SliceManifold F (-1/2) 4` about `x`;
* `SliceFullHeightBallChartStatement`: full heights give, for every point of `N` within `1/8` of
  `x`, a chart of `F` at time `-1/2` with times `⊇ J`.

The closure is the `hfull` step: survival excludes the death alternative of 7a-5a, so the heights
are full. All three children are generic metric-flow statements (no rows). No binder is
`hCharts`, Prop 17.3, a Cor 17.2 frontier, `Unif`, `hOther`, a Nash transfer, `prop161_frontier`,
`cor162_canonical_frontier`, `NoncollapsedRFLimit*`, `ℛ = ℛ*`, `Box210NullEvery`, fixed-time
nullity or `hBoot`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry TopologicalSpace
open Bamler Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u
namespace RicciFlow.Bamler.Structure

/-- **Child 7a-3(i-c-2b): survival of the half-radius point from a chart** (generic metric flow;
Bamler II Definition 9.3 and Theorem 9.12(a); Bamler III arXiv:2009.03243v2 `RF-30-arxiv-2.tex`
line 7142). With the binders of `SliceHalfRadiusBallChartStatement` (no heights), if a regular
chart `c'` of `F` through `x` at time `-1/2` has times `⊇ J = (-3/4, -1/4)`, then the regular
point `x'` of `F|J` over `x` survives in `F|J` to `t(x') + T'` for every `T' ∈ [0, 1/4)`.

*Route.* `t(x') = -1/2` (`restrictSpaceTimeEquiv` keeps times; `x` lies in the slice `-1/2`).
Restrict `c'` to the times `J` (`RegularChart.restrictFlowTime`, a chart of `F|J` with times
`J`, every time of `J` an open chart time); it lies in the atlas of the regular part
`(F.restrict hJ).regularPartSpacetime`, and `survivesTo_chart_of_mem_times` (as in
`exists_regularChart_of_sliceOpens_fiber`) gives survival of `c'(b, -1/2) = x'` to every time of
`J`, in particular to `-1/2 + T' ∈ [-1/2, -1/4)`. Size: 60–120 (the chart restriction and the
point identification).

*Refute verdict.* Not vacuous (static flat `ℝ⁴`, `I = (-∞, 0]`, `c'` the static chart; every point
survives on `J`). Not over-strong: `T' < 1/4` keeps `t(x') + T' < -1/4` inside `J` (at `T' = 1/4`
the time leaves `J` and survival in `F|J` is false). The concentration and order-connectedness
binders are carried for the compatibility of `F|J`'s charts with `F`'s, not used for survival.
Quantifier order: `T'` universal after the chart. -/
def SliceHalfRadiusChartSurvivalStatement : Prop :=
  ∀ {I : Set ℝ} (F : MetricFlow.{u} I) {H : ℝ≥0}, F.IsHConcentrated H → I.OrdConnected →
  ∀ (hJ : Ioo (-3 / 4 : ℝ) (-1 / 4) ⊆ I)
    (hcompat : ∀ c d : (F.restrict hJ).RegularChart,
      c.toRegularPartChart.Compatible d.toRegularPartChart)
    (x : SliceManifold F (-1 / 2) 4) (x' : (F.restrict hJ).regularPart),
    (F.restrictSpaceTimeEquiv hJ (x' : (F.restrict hJ).SpaceTime)).val =
      ((x : F.regularPart) : F.SpaceTime) →
    (∃ (c' : F.RegularChart) (b : c'.Carrier) (h₁ : (-1 / 2 : ℝ) ∈ c'.times),
      Ioo (-3 / 4 : ℝ) (-1 / 4) ⊆ c'.times ∧
        c'.toSpaceTime (b, ⟨-1 / 2, h₁⟩) = ((x : F.regularPart) : F.SpaceTime)) →
    ∀ T' : ℝ, 0 ≤ T' → T' < 1 / 4 →
      ((((x' : (F.restrict hJ).SpaceTime).time : ℝ)) + T') ∈
        ((F.restrict hJ).regularPartSpacetime ordConnected_Ioo halfRadiusWindow_nontrivial
          hcompat).survivalTimes x'

/-- **Child 7a-3(i-c-2a-i): full heights give a compact slice ball** (generic metric flow;
Bamler II Definition 9.6, Theorem 9.58 read in the slice manifold; Bamler III
arXiv:2009.03243v2 `RF-30-arxiv-2.tex` line 7142). With the binders of
`SliceHalfRadiusBallChartStatement`, if `P°(x'; r', -r'², r'²)` is unscathed in `F|J` for every
`r' ∈ (0, 1/2)`, then the closure of the `1/8`-ball of `N = SliceManifold F (-1/2) 4` about `x`
is compact.

*Route.* The slice distance of `F|J` at `-1/2` is at most `d_N` on `N` (curves in `N` are curves
in the slice; `SliceManifold.sliceEDist_eq_riemannianEDistOf` for `F`, and charts of `F`
restrict to `F|J`, `restrict_regularCharts_compatible`), so the image of `B_N(x, 3/16)` lies in
`B(x', 3/16)`, relatively compact by the first clause of `IsOpenUnscathed` at `r' = 1/4`
(`D' = 3/16 < 1/4`). The map `N → (F|J)_{-1/2}` is an open embedding on the dimension-`4` part
(`isOpenEmbedding` of the slice maps, `SliceManifold.toSliceManifold`), so a sequence in
`B_N(x, 1/8)` has a subsequence converging in the slice to a point of `closure B(x', 3/16)`, which
is regular of dimension `4` and the limit in `N`; hence the closure in `N` is compact. Reuse:
`SliceEDistComparison` (`isCompact_closure_riemannianBallOf_restrictOpen_sliceBallOpens`,
`riemannianEDistOf_restrictOpen_sliceBallOpens_lt`). Size: 150–250.

*Refute verdict.* Not vacuous (static flat `ℝ⁴`: closed balls are compact). Not over-strong: the
radius `1/8` leaves room `1/8 < 3/16 < 1/4 < 1/2` for the closure inside an unscathed ball; the
hypothesis is the full-height family that 7a-5a plus a chart provides. Without the relative
compactness clause of `IsOpenUnscathed` (e.g. a flat `ℝ⁴` minus a point) the conclusion fails,
and that clause is part of the hypothesis. Quantifier order: the radius `1/8` is fixed. -/
def SliceFullHeightBallCompactStatement : Prop :=
  ∀ {I : Set ℝ} (F : MetricFlow.{u} I) {H : ℝ≥0}, F.IsHConcentrated H → I.OrdConnected →
  ∀ (hJ : Ioo (-3 / 4 : ℝ) (-1 / 4) ⊆ I)
    (hcompat : ∀ c d : (F.restrict hJ).RegularChart,
      c.toRegularPartChart.Compatible d.toRegularPartChart)
    (x : SliceManifold F (-1 / 2) 4) (x' : (F.restrict hJ).regularPart),
    (F.restrictSpaceTimeEquiv hJ (x' : (F.restrict hJ).SpaceTime)).val =
      ((x : F.regularPart) : F.SpaceTime) →
    (∀ r' : ℝ, 0 < r' → r' < 1 / 2 →
      ((F.restrict hJ).regularPartSpacetime ordConnected_Ioo halfRadiusWindow_nontrivial
        hcompat).IsOpenUnscathed x' r' (r' ^ 2) (r' ^ 2)) →
    IsCompact (closure (riemannianBallOf (SliceManifold.metric F (-1 / 2) 4) x (1 / 8)))

/-- **Child 7a-3(i-c-2a-ii): full heights give charts over `J` near `x`** (generic metric flow;
Bamler II Theorem 9.58 and journal Theorem 9.12(a); Bamler III arXiv:2009.03243v2
`RF-30-arxiv-2.tex` line 7142). With the binders of `SliceHalfRadiusBallChartStatement` and full
heights at `x'` for every `r' ∈ (0, 1/2)`, every `z'` of `N = SliceManifold F (-1/2) 4` with
`d_N(x, z') < 1/8` lies at time `-1/2` on a regular chart of `F` whose times contain
`J = (-3/4, -1/4)`.

*Route.* The point `z''` of `F|J` over `z'` (a chart of `F` through `z'` restricts to `F|J`)
has `d(x', z'') ≤ d_N(x, z') < 1/8` (as in the compactness child), so
`B(z'', 1/8) ⊆ B(x', 1/4) ⊆ B(x', r')` for every `r' ∈ (1/4, 1/2)`. The points of `B(x', r')`
survive on `(-1/2 - r'², -1/2 + r'²) ∩ J`, and these windows exhaust `J` as `r' ↗ 1/2`; the
balls `B(z'', D')`, `D' < 1/8`, are relatively compact (inside `B(x', 3/16)`). Hence
`P(z''; A, -10, 10)` is unscathed in `F|J` for `A < 1/8` (`IsUnscathed`: the closed window meets
`J` in `J`), and `exists_regularChart_of_isUnscathed_restrict_Ioo` (via
`unscathedChartRealizationK`) gives the chart of `F` over all of `J`. Size: 150–250.

*Refute verdict.* Not vacuous (static flat `ℝ⁴`: the static chart `ℝ⁴ × (-∞, 0]`). Not
over-strong: full heights at every `r' < 1/2` are needed to reach both ends of `J`; a single
radius would give a strictly smaller window. Quantifier order: the chart depends on `z'`; the
radius `1/8` is uniform. -/
def SliceFullHeightBallChartStatement : Prop :=
  ∀ {I : Set ℝ} (F : MetricFlow.{u} I) {H : ℝ≥0}, F.IsHConcentrated H → I.OrdConnected →
  ∀ (hJ : Ioo (-3 / 4 : ℝ) (-1 / 4) ⊆ I)
    (hcompat : ∀ c d : (F.restrict hJ).RegularChart,
      c.toRegularPartChart.Compatible d.toRegularPartChart)
    (x : SliceManifold F (-1 / 2) 4) (x' : (F.restrict hJ).regularPart),
    (F.restrictSpaceTimeEquiv hJ (x' : (F.restrict hJ).SpaceTime)).val =
      ((x : F.regularPart) : F.SpaceTime) →
    (∀ r' : ℝ, 0 < r' → r' < 1 / 2 →
      ((F.restrict hJ).regularPartSpacetime ordConnected_Ioo halfRadiusWindow_nontrivial
        hcompat).IsOpenUnscathed x' r' (r' ^ 2) (r' ^ 2)) →
    ∀ z' : SliceManifold F (-1 / 2) 4,
      riemannianEDistOf (SliceManifold.metric F (-1 / 2) 4) x z' < ENNReal.ofReal (1 / 8) →
      ∃ (c' : F.RegularChart) (b : c'.Carrier) (h₁ : (-1 / 2 : ℝ) ∈ c'.times),
        Ioo (-3 / 4 : ℝ) (-1 / 4) ⊆ c'.times ∧
          c'.toSpaceTime (b, ⟨-1 / 2, h₁⟩) = ((z' : F.regularPart) : F.SpaceTime)

/-- **Child 7a-3(i-c-2) over its children.** The chart through `x` gives survival of `x'` on
`[t(x'), t(x') + 1/4)` (child (b)); for `r' < 1/2` the height `T' ≤ r'² < 1/4` of 7a-5a cannot be
a death time, so `T' = r'²` (the `hfull` step of `halfRadiusChart_of_heights_of_survival`);
children (a-i) and (a-ii) turn the full heights into the compact ball and the charts. -/
theorem sliceHalfRadiusBallChart_of_children
    (hsurv : SliceHalfRadiusChartSurvivalStatement.{u})
    (hcpt : SliceFullHeightBallCompactStatement.{u})
    (hchart : SliceFullHeightBallChartStatement.{u}) :
    SliceHalfRadiusBallChartStatement.{u} := by
  intro I F H hF hIo hJ hcompat x x' hxx' hheight hc
  have hs := hsurv F hF hIo hJ hcompat x x' hxx' hc
  have hfull : ∀ r' : ℝ, 0 < r' → r' < 1 / 2 →
      ((F.restrict hJ).regularPartSpacetime ordConnected_Ioo halfRadiusWindow_nontrivial
        hcompat).IsOpenUnscathed x' r' (r' ^ 2) (r' ^ 2) := by
    intro r' h0 h1
    obtain ⟨T', hT0, hTle, hU, hdeath⟩ := hheight r' h0 h1
    have hTeq : T' = r' ^ 2 := by
      by_contra hne
      have hlt : T' < r' ^ 2 := lt_of_le_of_ne hTle hne
      exact hdeath hlt (hs T' hT0.le (by nlinarith))
    rw [hTeq] at hU
    exact hU
  exact ⟨hcpt F hF hIo hJ hcompat x x' hxx' hfull,
    hchart F hF hIo hJ hcompat x x' hxx' hfull⟩

end RicciFlow.Bamler.Structure
