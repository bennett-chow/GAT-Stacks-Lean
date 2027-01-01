/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ChartRealization
import RicciFlow.Bamler.Spacetime.FlowBoxBasic

/-!
# Window reductions for charts over parabolic neighbourhoods

Companion of `RicciFlow.Bamler.MetricFlow.ChartRealization` (lane FB-0 of the flow-box plan, scout
S-FLOWBOX, lead decision D1). The named hypothesis `UnscathedChartRealizationK` is stated for all
real `T⁻`, `T⁺`; the paper's Definition 9.6 takes `T⁻, T⁺ ≥ 0`. This file shows that the general
statement follows, flow by flow, from its `T⁻, T⁺ ≥ 0` form, so the proof lanes only need that form.

## Main results

- `RegularChart.IsChartOver.of_window_subset`, `IsChartOver.mono_window`,
  `IsChartOver.of_window_eq_empty`: a chart over `P(x; A, -T'⁻, T'⁺)` is a chart over
  `P(x; A, -T⁻, T⁺)` when the open window `(t - T⁻, t + T⁺) ∩ I` is smaller, in particular for
  `T⁻ ≤ T'⁻`, `T⁺ ≤ T'⁺`, or when it is empty (only the `window` field depends on `T^±`).
- `RegularChart.exists_isChartOver_of_forall_nonneg`: **the per-flow reduction.** If every
  unscathed `P(x; A, -T⁻, T⁺)` of one flow with `A > 0`, `T⁻, T⁺ ≥ 0` carries a chart over it,
  then every unscathed `P(x; A, -T⁻, T⁺)` with `A > 0` does. If the closed window meets `I`, use
  `IsUnscathed.max_zero` and `mono_window`; otherwise the open window is empty, and
  `IsUnscathed.zero_zero` with `of_window_eq_empty` applies.
- `unscathedChartRealizationK_of_nonneg`: hence `UnscathedChartRealizationK` from its
  `T⁻, T⁺ ≥ 0` form.
-/

open Set Filter Topology
open RicciFlow.Geometry

noncomputable section

namespace Bamler.MetricFlow

universe u

variable {I : Set ℝ} {F : MetricFlow.{u} I}

namespace RegularChart.IsChartOver

variable {hI : I.OrdConnected} {hIn : I.Nontrivial}
  {hcompat : ∀ φ ψ : F.RegularChart, φ.toRegularPartChart.Compatible ψ.toRegularPartChart}
  {ψ : F.RegularChart} {y : ψ.Carrier} {x : F.regularPart} {A Tm Tp Tm' Tp' : ℝ}

/-- **A chart over a neighbourhood with a larger open window**: if `ψ` is a chart over
`P(x; A, -T'⁻, T'⁺)` and the open window `(t - T⁻, t + T⁺) ∩ I` lies in `(t - T'⁻, t + T'⁺) ∩ I`,
then `ψ` is a chart over `P(x; A, -T⁻, T⁺)`. -/
theorem of_window_subset (h : ψ.IsChartOver hI hIn hcompat y x A Tm' Tp')
    (hw : Ioo ((x : F.SpaceTime).time - Tm) ((x : F.SpaceTime).time + Tp) ∩ I ⊆
      Ioo ((x : F.SpaceTime).time - Tm') ((x : F.SpaceTime).time + Tp') ∩ I) :
    ψ.IsChartOver hI hIn hcompat y x A Tm Tp :=
  { h with window := hw.trans h.window }

/-- **Monotonicity in the window** (lane FB-0): a chart over `P(x; A, -T'⁻, T'⁺)` is a chart over
`P(x; A, -T⁻, T⁺)` for `T⁻ ≤ T'⁻` and `T⁺ ≤ T'⁺`. -/
theorem mono_window (h : ψ.IsChartOver hI hIn hcompat y x A Tm' Tp') (hm : Tm ≤ Tm')
    (hp : Tp ≤ Tp') : ψ.IsChartOver hI hIn hcompat y x A Tm Tp :=
  h.of_window_subset (inter_subset_inter_left _ (Ioo_subset_Ioo (by linarith) (by linarith)))

/-- **An empty window** (lane FB-0): if the open window `(t - T⁻, t + T⁺) ∩ I` is empty, a chart
over `P(x; A, -T'⁻, T'⁺)` for any `T'^±` (for instance `T'^± = 0`) is a chart over
`P(x; A, -T⁻, T⁺)`. -/
theorem of_window_eq_empty (h : ψ.IsChartOver hI hIn hcompat y x A Tm' Tp')
    (he : Ioo ((x : F.SpaceTime).time - Tm) ((x : F.SpaceTime).time + Tp) ∩ I = ∅) :
    ψ.IsChartOver hI hIn hcompat y x A Tm Tp :=
  h.of_window_subset (by rw [he]; exact empty_subset _)

end RegularChart.IsChartOver

/-- **The per-flow reduction to `T⁻, T⁺ ≥ 0`** (lane FB-0, lead decision D1). For one metric flow
with compatible regular charts: if every unscathed `P(x; A, -T⁻, T⁺)` with `A > 0`, `T⁻ ≥ 0`,
`T⁺ ≥ 0` carries a regular chart over it, then every unscathed `P(x; A, -T⁻, T⁺)` with `A > 0`
does. If the closed window `[t - T⁻, t + T⁺]` meets `I`, `IsUnscathed.max_zero` gives
unscathedness with `max(T^±, 0)` and `mono_window` shrinks the chart's window back; otherwise the
open window is empty and a chart over `P(x; A, 0, 0)` (`IsUnscathed.zero_zero`) serves. -/
theorem RegularChart.exists_isChartOver_of_forall_nonneg (hI : I.OrdConnected)
    (hIn : I.Nontrivial)
    (hcompat : ∀ φ ψ : F.RegularChart, φ.toRegularPartChart.Compatible ψ.toRegularPartChart)
    (hK : ∀ (x : F.regularPart) (A Tm Tp : ℝ), 0 < A → 0 ≤ Tm → 0 ≤ Tp →
      (F.regularPartSpacetime hI hIn hcompat).IsUnscathed x A Tm Tp →
      ∃ (ψ : F.RegularChart) (y : ψ.Carrier), ψ.IsChartOver hI hIn hcompat y x A Tm Tp)
    (x : F.regularPart) {A Tm Tp : ℝ} (hA : 0 < A)
    (h : (F.regularPartSpacetime hI hIn hcompat).IsUnscathed x A Tm Tp) :
    ∃ (ψ : F.RegularChart) (y : ψ.Carrier), ψ.IsChartOver hI hIn hcompat y x A Tm Tp := by
  by_cases hne : (Icc ((x : F.SpaceTime).time - Tm) ((x : F.SpaceTime).time + Tp) ∩ I).Nonempty
  · obtain ⟨ψ, y, hψ⟩ := hK x A (max Tm 0) (max Tp 0) hA (le_max_right _ _) (le_max_right _ _)
      (h.max_zero hne)
    exact ⟨ψ, y, hψ.mono_window (le_max_left _ _) (le_max_left _ _)⟩
  · obtain ⟨ψ, y, hψ⟩ := hK x A 0 0 hA le_rfl le_rfl h.zero_zero
    refine ⟨ψ, y, hψ.of_window_eq_empty ?_⟩
    rw [not_nonempty_iff_eq_empty] at hne
    exact subset_eq_empty (inter_subset_inter_left _ Ioo_subset_Icc_self) hne

/-- **`UnscathedChartRealizationK` from its `T⁻, T⁺ ≥ 0` form** (lane FB-0): the named statement
follows from the same statement restricted to `T⁻ ≥ 0` and `T⁺ ≥ 0` (the paper's range in
Definition 9.6), by `RegularChart.exists_isChartOver_of_forall_nonneg` for each flow. -/
theorem unscathedChartRealizationK_of_nonneg
    (hK : ∀ {I : Set ℝ} (F : MetricFlow.{u} I) (hI : I.OrdConnected) (hIn : I.Nontrivial)
      (hcompat : ∀ φ ψ : F.RegularChart, φ.toRegularPartChart.Compatible ψ.toRegularPartChart)
      (x : F.regularPart) (A Tm Tp : ℝ), 0 < A → 0 ≤ Tm → 0 ≤ Tp →
      (F.regularPartSpacetime hI hIn hcompat).IsUnscathed x A Tm Tp →
      ∃ (ψ : F.RegularChart) (y : ψ.Carrier), ψ.IsChartOver hI hIn hcompat y x A Tm Tp) :
    UnscathedChartRealizationK.{u} := fun F hI hIn hcompat x _ _ _ hA h =>
  RegularChart.exists_isChartOver_of_forall_nonneg hI hIn hcompat (hK F hI hIn hcompat) x hA h

end Bamler.MetricFlow

end
