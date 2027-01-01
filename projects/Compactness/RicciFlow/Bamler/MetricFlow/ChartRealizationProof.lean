/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.FlowBoxDistance
import RicciFlow.Bamler.MetricFlow.FlowBoxHeat
import RicciFlow.Bamler.MetricFlow.FlowBoxConjugate
import RicciFlow.Bamler.MetricFlow.FlowBoxLocalRepMetric
import RicciFlow.Bamler.MetricFlow.ChartRealizationWindow
import RicciFlow.Bamler.Spacetime.FlowBoxTimes

/-!
# The flow-box regular chart, and the proof of `UnscathedChartRealizationK`

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Section 9.2,
Definition 9.11, Theorem 9.12 and the proof of Lemma 9.23 (the chart over an unscathed parabolic
neighbourhood). Lane FB-9 of the flow-box plan (scout S-FLOWBOX): the assembly.

Let `P(x; A, -T⁻, T⁺)` be unscathed in the regular part `R = F.regularPartSpacetime hI hIn hcompat`
of a metric flow with compatible regular charts, `A > 0`, `T⁻, T⁺ ≥ 0`. Take the carrier
`S = B(x, A)` read in the slice manifold `SliceManifold F t(x) n` of the dimension `n` of `x`
(`sliceBallOpens`, IC-56), the times `J` of the hull of the open window and a neighbourhood of
`t(x)` (`IsUnscathed.exists_flowBoxTimes`, IC-54), and the flow box `(y, r) ↦ y(r)`. With the
pulled-back metrics `g'_r = Φ_r^* g_r` (FB-5b), this is a regular chart (Definition 9.11):
condition (2) is IC-54's `isOpenEmbedding_flowBoxSlice`, condition (3) is FB-6's
`flowBox_localIsometry`, and conditions (4), (5) are Air's `flowBox_heat` and `flowBox_conjugate`
(FB-7, FB-8), fed by Air's local representation `SliceManifold.flowBoxLocalRep_flowBoxMetric` and
the injectivity `SliceManifold.injective_flowBoxSlice` (`FlowBoxLocalRepMetric`, IC-61). It is a
chart over `P(x; A, -T⁻, T⁺)` (`RegularChart.IsChartOver`); so `UnscathedChartRealizationK` holds.

## Main definitions

- `RegularChart.flowBox hI hIn hcompat S hJc hJI hJ hsurv`: the regular chart with carrier the
  `Opens` subtype `S` of the slice manifold, times `J` (an interval, relatively open in `I`, until
  every time of which every point of `S` survives), metrics `flowBoxMetric hI hIn hcompat S` and
  slice maps `flowBoxSlice`.

## Main results

- `RegularChart.toSpaceTime_flowBox_self`: at the base time the chart is the inclusion.
- `RegularChart.isChartOver_flowBox`: the flow-box chart over `sliceBallOpens hI hIn hcompat n x A`
  with the hull times is a chart over `P(x; A, -T⁻, T⁺)` at the centre over `x`.
- `RegularChart.exists_isChartOver_of_isUnscathed`: every unscathed `P(x; A, -T⁻, T⁺)` with
  `A > 0`, `T⁻, T⁺ ≥ 0` carries a regular chart over it.
- `unscathedChartRealizationK`: **the named statement `UnscathedChartRealizationK` holds**, for all
  real `T^±`, through the per-flow reduction `unscathedChartRealizationK_of_nonneg` (FB-0).

## The local representation

Conditions (4) and (5) need the flow-box pre-chart to be locally represented: near every point
`y₀ ∈ S` and time `r₀ ∈ J` it is a regular chart `ψ` read through a time-independent isometric
local diffeomorphism `θ` on an open `U ∋ y₀`, on the times `J ∩ ψ.openTimes`. This is Air's
`SliceManifold.flowBoxLocalRep_flowBoxMetric` (IC-61): the slice clause is IC-54's local form, and
the metric clause `θ^* g^ψ_r = g'_r` on `U` is FB-5b's germ form
`inner_flowBoxMetric_eq_of_eventuallyEq` at every point of the open `U`. The slice maps are
injective by Air's `SliceManifold.injective_flowBoxSlice`. (Until hygiene-6 this file proved the
same two facts as private helpers; P-FB6's deviation D2.)
-/

open Set Filter MeasureTheory Topology TopologicalSpace
open DifferentialGeometry RicciFlow.Geometry
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace Bamler.MetricFlow

universe u

variable {I : Set ℝ} {F : MetricFlow.{u} I} {t : ℝ} {n : ℕ}
  (hI : I.OrdConnected) (hIn : I.Nontrivial)
  (hcompat : ∀ φ ψ : F.RegularChart, φ.toRegularPartChart.Compatible ψ.toRegularPartChart)

/-- **The flow-box regular chart** (lane FB-9). Let `S` be an open set of the slice manifold
`SliceManifold F t n` and `J ⊆ I` an interval, relatively open in `I`, such that every point of
`S` survives until every time of `J`. The regular chart has carrier the `Opens` subtype `S`
(σ-compact by `sigmaCompactSpace_opens`), dimension `n`, times `J`, the pulled-back Ricci flow
`g'_r = Φ_r^* g_r` (`flowBoxMetric`, FB-5b) and the slice maps `flowBoxSlice`; conditions (2)–(5)
of Definition 9.11 are IC-54's `isOpenEmbedding_flowBoxSlice`, FB-6's `flowBox_localIsometry`, and
Air's `flowBox_heat` and `flowBox_conjugate` (FB-7, FB-8), applied to Air's
`SliceManifold.flowBoxLocalRep_flowBoxMetric` and `SliceManifold.injective_flowBoxSlice`
(IC-61). -/
def RegularChart.flowBox (S : Opens (SliceManifold F t n)) {J : Set ℝ} (hJc : J.OrdConnected)
    (hJI : J ⊆ I) (hJ : ∀ r ∈ J, J ∈ 𝓝[I] r)
    (hsurv : ∀ y ∈ S, J ⊆ (F.regularPartSpacetime hI hIn hcompat).survivalTimes
      (y : F.regularPart)) : F.RegularChart :=
  haveI := SliceManifold.sigmaCompactSpace_opens hI hIn S
  { dim := n
    Carrier := S
    times := J
    ordConnected_times := hJc
    times_subset := hJI
    metric := SliceManifold.flowBoxMetric hI hIn hcompat S
    isRicciFlowOn := SliceManifold.isRicciFlowOn_flowBoxMetric hI hIn hcompat S hsurv
    slice := fun r =>
      SliceManifold.flowBoxSlice hI hIn hcompat S r (hJI r.2) fun y hy => hsurv y hy r.2
    isOpenEmbedding := SliceManifold.isOpenEmbedding_flowBoxSlice hI hIn hcompat S hJI hJ hsurv
    localIsometry := SliceManifold.flowBox_localIsometry hI hIn hcompat S hJI hsurv
    heat := flowBox_heat
      (SliceManifold.flowBoxLocalRep_flowBoxMetric hI hIn hcompat S hJI hsurv)
    conjugate :=
      flowBox_conjugate
        (SliceManifold.flowBoxLocalRep_flowBoxMetric hI hIn hcompat S hJI hsurv)
        fun r => SliceManifold.injective_flowBoxSlice hI hIn hcompat S r (hJI r.2) _ }

/-- **At the base time the flow-box chart is the inclusion**: if `t ∈ J`, the flow-box chart
sends `(y, t)` to the point `y` itself in space-time. -/
theorem RegularChart.toSpaceTime_flowBox_self (S : Opens (SliceManifold F t n)) {J : Set ℝ}
    (hJc : J.OrdConnected) (hJI : J ⊆ I) (hJ : ∀ r ∈ J, J ∈ 𝓝[I] r)
    (hsurv : ∀ y ∈ S, J ⊆ (F.regularPartSpacetime hI hIn hcompat).survivalTimes
      (y : F.regularPart)) (htJ : t ∈ J) (y : S) :
    (RegularChart.flowBox hI hIn hcompat S hJc hJI hJ hsurv).toSpaceTime (y, ⟨t, htJ⟩) =
      (((y : SliceManifold F t n) : F.regularPart) : F.SpaceTime) :=
  SliceManifold.mk_flowBoxSlice_self hI hIn hcompat S (hJI htJ) _ y

/-- **The flow-box chart is a chart over the unscathed neighbourhood** (lane FB-9). Let
`P(x; A, -T⁻, T⁺)` be unscathed in `R`, `A > 0`, and `J ⊆ I` an interval, relatively open in `I`,
containing `t(x)` and the open window `(t(x) - T⁻, t(x) + T⁺) ∩ I`, a neighbourhood of `t(x)` in
`I`, until every time of which every point of the slice ball `B(x, A)` survives (the hull of
`IsUnscathed.exists_flowBoxTimes`). For a point `x₀` of the slice manifold `SliceManifold F t(x) n`
over `x`, the flow-box chart with carrier `sliceBallOpens hI hIn hcompat n x A` and times `J` is a
chart over `P(x; A, -T⁻, T⁺)` at the centre `x₀`. `time_mem`, `nhdsWithin_time` and `window` are
the hull; `apply_eq` is `toSpaceTime_flowBox_self`; `isCompact_closure` and `cover` are FB-6's
slice-ball fields. -/
theorem RegularChart.isChartOver_flowBox (x : F.regularPart) {A Tm Tp : ℝ} (hA : 0 < A)
    (h : (F.regularPartSpacetime hI hIn hcompat).IsUnscathed x A Tm Tp) {J : Set ℝ}
    (hJc : J.OrdConnected) (hJI : J ⊆ I) (hJ : ∀ r ∈ J, J ∈ 𝓝[I] r)
    (htJ : ((x : F.SpaceTime).time : ℝ) ∈ J) (hJt : J ∈ 𝓝[I] ((x : F.SpaceTime).time : ℝ))
    (hwin : Ioo (((x : F.SpaceTime).time : ℝ) - Tm) ((x : F.SpaceTime).time + Tp) ∩ I ⊆ J)
    (hsurv : ∀ z ∈ (F.regularPartSpacetime hI hIn hcompat).sliceBall x A,
      J ⊆ (F.regularPartSpacetime hI hIn hcompat).survivalTimes z)
    {x₀ : SliceManifold F ((x : F.SpaceTime).time : ℝ) n} (hx₀ : (x₀ : F.regularPart) = x) :
    (RegularChart.flowBox hI hIn hcompat (SliceManifold.sliceBallOpens hI hIn hcompat n x A) hJc
        hJI hJ fun _ hy => hsurv _ hy).IsChartOver hI hIn hcompat
      ⟨x₀, SliceManifold.mem_sliceBallOpens_self hI hIn hcompat hx₀ hA⟩ x A Tm Tp where
  time_mem := htJ
  apply_eq := (RegularChart.toSpaceTime_flowBox_self hI hIn hcompat _ hJc hJI hJ _ htJ _).trans
    (congrArg Subtype.val hx₀)
  nhdsWithin_time := hJt
  window := hwin
  isCompact_closure _ ha :=
    SliceManifold.isCompact_closure_riemannianBallOf_flowBoxMetric_sliceBallOpens hI hIn hcompat
      hx₀ h _ rfl ha
  cover := SliceManifold.exists_mem_riemannianBallOf_flowBoxMetric_sliceBallOpens hI hIn hcompat
    hx₀ _ rfl (hJI htJ) fun _ hy => hsurv _ hy htJ

/-- **Every unscathed parabolic neighbourhood with `T⁻, T⁺ ≥ 0` carries a regular chart over it**
(lane FB-9): for a metric flow with compatible regular charts, if `P(x; A, -T⁻, T⁺)` is unscathed
in `R`, `A > 0`, `T⁻, T⁺ ≥ 0`, the flow-box chart over the slice ball `B(x, A)` (in the dimension
of `x`) with the hull times is a chart over it (`isChartOver_flowBox`). -/
theorem RegularChart.exists_isChartOver_of_isUnscathed (x : F.regularPart) {A Tm Tp : ℝ}
    (hA : 0 < A) (hm : 0 ≤ Tm) (hp : 0 ≤ Tp)
    (h : (F.regularPartSpacetime hI hIn hcompat).IsUnscathed x A Tm Tp) :
    ∃ (ψ : F.RegularChart) (y : ψ.Carrier), ψ.IsChartOver hI hIn hcompat y x A Tm Tp := by
  obtain ⟨J, hJc, hJI, hJ, htJ, hJt, hwin, hsurv⟩ := h.exists_flowBoxTimes hm hp
  obtain ⟨_, x₀, hx₀⟩ := SliceManifold.exists_val_eq x
  exact ⟨_, _, RegularChart.isChartOver_flowBox hI hIn hcompat x hA h hJc hJI hJ htJ hJt hwin
    hsurv hx₀⟩

/-- **`UnscathedChartRealizationK` holds** (lane FB-9; Bamler, Inventiones 2023, the chart of the
proof of Lemma 9.23 and Theorem 9.12): for a metric flow over a non-degenerate interval with
compatible regular charts, every unscathed parabolic neighbourhood `P(x; A, -T⁻, T⁺)` of a regular
point, `A > 0`, carries a regular chart over it. For `T⁻, T⁺ ≥ 0` this is
`RegularChart.exists_isChartOver_of_isUnscathed` (the flow-box chart); the general case is the
per-flow reduction `unscathedChartRealizationK_of_nonneg` (lane FB-0). -/
theorem unscathedChartRealizationK : UnscathedChartRealizationK.{u} :=
  unscathedChartRealizationK_of_nonneg fun F hI hIn hcompat x _ _ _ hA hm hp h =>
    RegularChart.exists_isChartOver_of_isUnscathed (F := F) hI hIn hcompat x hA hm hp h

end Bamler.MetricFlow

end
