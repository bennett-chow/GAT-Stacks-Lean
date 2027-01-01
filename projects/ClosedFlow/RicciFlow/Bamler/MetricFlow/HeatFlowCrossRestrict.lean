/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.HeatFlowRestrict

/-!
# Restricting heat flows of a restricted metric flow to a smaller set of times

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Definitions 3.5
(restriction), 3.8 (heat flows) and 3.13 (conjugate heat flows). A prerequisite of lanes FB-7 and
FB-8 of the flow-box plan (scout S-FLOWBOX, missing piece 8) toward the named hypothesis
`UnscathedChartRealizationK`.

The chart conditions (4) and (5) of Definition 9.11 (`RegularChart.heat`,
`RegularChart.conjugate`) quantify over heat flows and conjugate heat flows of
`F.restrict (hJ.trans φ.times_subset)` for subintervals `J` of the chart interval. Gluing chart
conditions over subintervals moves (conjugate) heat flows of `F.restrict hJ` to `F.restrict hJ'`
for `J' ⊆ J`; the two restricted flows are different terms.

## Main definitions

- `HeatFlow.crossRestrict u hJ' hJ'J`: the heat flow of `F.restrict hJ'` with the values of the
  heat flow `u` of `F.restrict hJ` at the times of `J' ⊆ J`.
- `ConjugateHeatFlow.crossRestrict μ hJ' hJ'J`: the same for conjugate heat flows.

## Main results

- The evaluation lemmas (`rfl`), compatibility with `HeatFlow.restrict` and
  `ConjugateHeatFlow.restrict` of `F` (`HeatFlow.restrict_crossRestrict`,
  `ConjugateHeatFlow.restrict_crossRestrict`), transitivity, the identity restriction, and the
  transfer of uniform bounds (`HeatFlow.exists_abs_value_le_crossRestrict`), which is the
  boundedness hypothesis of condition (4).
- `HeatFlow.crossRestrict_eq_restrict`, `ConjugateHeatFlow.crossRestrict_eq_restrict`: the
  cross-restriction is `HeatFlow.restrict` of the restricted flow `F.restrict hJ`, read in the type
  of heat flows of `F.restrict hJ'` (the two restricted flows are definitionally equal).

The chart-wise forms of journal Theorem 9.12(c), (d) (`RegularChart.isHeatOn_of_heatFlow`,
`RegularChart.exists_conjugateDensity` in `RegularPart`) already accept (conjugate) heat flows over
any interval `I'' ⊆ I` and restrict them internally; these are the statements FB-7 and FB-8 apply
to each local chart piece.
-/

universe u

namespace Bamler.MetricFlow

variable {I : Set ℝ} {F : MetricFlow.{u} I} {J J' J'' : Set ℝ}

namespace HeatFlow

/-- **Cross-restriction of a heat flow**: a heat flow of `F.restrict hJ` restricted to the times of
`J' ⊆ J`, as a heat flow of `F.restrict hJ'`. -/
noncomputable def crossRestrict {hJ : J ⊆ I} (u : (F.restrict hJ).HeatFlow) (hJ' : J' ⊆ I)
    (hJ'J : J' ⊆ J) : (F.restrict hJ').HeatFlow where
  value t := u.value ⟨t, hJ'J t.2⟩
  integrable s t hst x := u.integrable ⟨s, hJ'J s.2⟩ ⟨t, hJ'J t.2⟩ hst x
  reproduction s t hst x := u.reproduction ⟨s, hJ'J s.2⟩ ⟨t, hJ'J t.2⟩ hst x

/-- The values of a cross-restricted heat flow are the values of the heat flow. -/
@[simp] theorem crossRestrict_value {hJ : J ⊆ I} (u : (F.restrict hJ).HeatFlow) (hJ' : J' ⊆ I)
    (hJ'J : J' ⊆ J) (t : J') : (u.crossRestrict hJ' hJ'J).value t = u.value ⟨t, hJ'J t.2⟩ :=
  rfl

/-- **Compatibility with the restriction of heat flows of `F`**: restricting a heat flow of `F` to
`J` and then to `J' ⊆ J` is restricting it to `J'`. -/
@[simp] theorem restrict_crossRestrict (v : F.HeatFlow) (hJ : J ⊆ I) (hJ' : J' ⊆ I)
    (hJ'J : J' ⊆ J) : (v.restrict F hJ).crossRestrict hJ' hJ'J = v.restrict F hJ' :=
  rfl

/-- Cross-restriction is transitive. -/
@[simp] theorem crossRestrict_crossRestrict {hJ : J ⊆ I} (u : (F.restrict hJ).HeatFlow)
    (hJ' : J' ⊆ I) (hJ'J : J' ⊆ J) (hJ'' : J'' ⊆ I) (hJ''J' : J'' ⊆ J') :
    (u.crossRestrict hJ' hJ'J).crossRestrict hJ'' hJ''J' =
      u.crossRestrict hJ'' (hJ''J'.trans hJ'J) :=
  rfl

/-- Cross-restriction to the same set of times is the identity. -/
@[simp] theorem crossRestrict_self {hJ : J ⊆ I} (u : (F.restrict hJ).HeatFlow) :
    u.crossRestrict hJ subset_rfl = u :=
  rfl

/-- The cross-restriction is the restriction `HeatFlow.restrict` of the heat flow of the restricted
flow `F.restrict hJ`, read as a heat flow of `F.restrict hJ'` (the restricted flows
`(F.restrict hJ).restrict hJ'J` and `F.restrict hJ'` are definitionally equal). -/
theorem crossRestrict_eq_restrict {hJ : J ⊆ I} (u : (F.restrict hJ).HeatFlow) (hJ' : J' ⊆ I)
    (hJ'J : J' ⊆ J) :
    u.crossRestrict hJ' hJ'J = (u.restrict (F.restrict hJ) hJ'J : (F.restrict hJ').HeatFlow) :=
  rfl

/-- **Uniform bounds pass to the cross-restriction** (the boundedness hypothesis of condition (4)
of Definition 9.11). -/
theorem exists_abs_value_le_crossRestrict {hJ : J ⊆ I} {u : (F.restrict hJ).HeatFlow}
    (hu : ∃ C : ℝ, ∀ t y, |u.value t y| ≤ C) (hJ' : J' ⊆ I) (hJ'J : J' ⊆ J) :
    ∃ C : ℝ, ∀ t y, |(u.crossRestrict hJ' hJ'J).value t y| ≤ C :=
  let ⟨C, hC⟩ := hu
  ⟨C, fun t y => hC ⟨t, hJ'J t.2⟩ y⟩

end HeatFlow

namespace ConjugateHeatFlow

/-- **Cross-restriction of a conjugate heat flow**: a conjugate heat flow of `F.restrict hJ`
restricted to the times of `J' ⊆ J`, as a conjugate heat flow of `F.restrict hJ'`. -/
noncomputable def crossRestrict {hJ : J ⊆ I} (μ : (F.restrict hJ).ConjugateHeatFlow)
    (hJ' : J' ⊆ I) (hJ'J : J' ⊆ J) : (F.restrict hJ').ConjugateHeatFlow where
  probability t := μ.probability ⟨t, hJ'J t.2⟩
  reproduction s t hst := μ.reproduction ⟨s, hJ'J s.2⟩ ⟨t, hJ'J t.2⟩ hst

/-- The measures of a cross-restricted conjugate heat flow are the measures of the conjugate heat
flow. -/
@[simp] theorem crossRestrict_probability {hJ : J ⊆ I} (μ : (F.restrict hJ).ConjugateHeatFlow)
    (hJ' : J' ⊆ I) (hJ'J : J' ⊆ J) (t : J') :
    (μ.crossRestrict hJ' hJ'J).probability t = μ.probability ⟨t, hJ'J t.2⟩ :=
  rfl

/-- **Compatibility with the restriction of conjugate heat flows of `F`**. -/
@[simp] theorem restrict_crossRestrict (μ : F.ConjugateHeatFlow) (hJ : J ⊆ I) (hJ' : J' ⊆ I)
    (hJ'J : J' ⊆ J) : (μ.restrict F hJ).crossRestrict hJ' hJ'J = μ.restrict F hJ' :=
  rfl

/-- Cross-restriction of conjugate heat flows is transitive. -/
@[simp] theorem crossRestrict_crossRestrict {hJ : J ⊆ I} (μ : (F.restrict hJ).ConjugateHeatFlow)
    (hJ' : J' ⊆ I) (hJ'J : J' ⊆ J) (hJ'' : J'' ⊆ I) (hJ''J' : J'' ⊆ J') :
    (μ.crossRestrict hJ' hJ'J).crossRestrict hJ'' hJ''J' =
      μ.crossRestrict hJ'' (hJ''J'.trans hJ'J) :=
  rfl

/-- Cross-restriction of conjugate heat flows to the same set of times is the identity. -/
@[simp] theorem crossRestrict_self {hJ : J ⊆ I} (μ : (F.restrict hJ).ConjugateHeatFlow) :
    μ.crossRestrict hJ subset_rfl = μ :=
  rfl

/-- The cross-restriction is the restriction `ConjugateHeatFlow.restrict` of the conjugate heat
flow of the restricted flow `F.restrict hJ`, read as a conjugate heat flow of `F.restrict hJ'`. -/
theorem crossRestrict_eq_restrict {hJ : J ⊆ I} (μ : (F.restrict hJ).ConjugateHeatFlow)
    (hJ' : J' ⊆ I) (hJ'J : J' ⊆ J) :
    μ.crossRestrict hJ' hJ'J =
      (μ.restrict (F.restrict hJ) hJ'J : (F.restrict hJ').ConjugateHeatFlow) :=
  rfl

end ConjugateHeatFlow

end Bamler.MetricFlow
