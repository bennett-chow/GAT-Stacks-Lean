/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Spacetime.OpenParabolic
import RicciFlow.Bamler.MetricFlow.ConvergenceChartRegularClauses

/-!
# Open parabolic neighbourhoods unscathed in the regular part, from one chart

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Section 9.4,
the `r_*(α)` clause of Lemma 9.23 (TeX l.5465–5476), whose conclusion says that
`P°(x_∞; r_*, -r_*², T)` is unscathed in `R^∞`. The `r_*(α)` lane, checkpoint RS-E (Air).

One regular chart is enough. Suppose the chart ball `B_{g'_{t₀}}(c, 2r)` at a relatively interior
time `t₀` is relatively compact, and the open window `(t₀ - Tm, t₀ + Tp)` consists of relatively
interior chart times. Then `P°(φ(c, t₀); r, -Tm, Tp)` is unscathed in the regular part `R`:
- lane G2's capture (`RegularChart.sliceBall_subset_image_riemannianBallOf`) puts the slice
  balls of radius `< r` inside the image of the compact chart ball, so their closures are
  compact;
- their points survive along chart worldlines over the window
  (`RicciFlowSpacetime.survivesTo_chart`).

## Main results

- `RegularChart.isOpenUnscathed_toRegularPartChart`: the statement above.

## Labels

`RegularChart.isOpenUnscathed_toRegularPartChart` is **P**.
-/

open Set Filter Topology
open DifferentialGeometry RicciFlow.Geometry
open RicciFlow.Analysis.Heat.SmoothKernel (borelOf)
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

universe u

namespace Bamler.MetricFlow.RegularChart

attribute [local instance] borelOf

variable {I : Set ℝ} {F : MetricFlow.{u} I} (hI : I.OrdConnected) (hIn : I.Nontrivial)
  (hcompat : ∀ φ ψ : F.RegularChart, φ.toRegularPartChart.Compatible ψ.toRegularPartChart)

/-- **`P°` unscathed in `R` from one chart**: if the chart ball `B_{g'_{t₀}}(c, 2r)` of a regular
chart `φ` at a relatively interior time `t₀` is relatively compact and the open window
`(t₀ - Tm, t₀ + Tp)`, with `Tm, Tp > 0`, lies in the relatively interior chart times, then the
open parabolic neighbourhood `P°(φ(c, t₀); r, -Tm, Tp)` is unscathed in the regular part `R`. -/
theorem isOpenUnscathed_toRegularPartChart (φ : F.RegularChart) (c : φ.Carrier) {t₀ : ℝ}
    (hT : t₀ ∈ φ.openTimes) {r Tm Tp : ℝ} (hr : 0 < r) (hTm : 0 < Tm) (hTp : 0 < Tp)
    (hK : IsCompact (closure (riemannianBallOf (φ.metric t₀) c (2 * r))))
    (hwin : Ioo (t₀ - Tm) (t₀ + Tp) ⊆ φ.openTimes) :
    (F.regularPartSpacetime hI hIn hcompat).IsOpenUnscathed (φ.toRegularPartChart (c, ⟨t₀, hT⟩))
      r Tm Tp := by
  have hcap := φ.sliceBall_subset_image_riemannianBallOf hI hIn hcompat c hT
    (by positivity : 0 < 2 * r) hK
  rw [mul_div_cancel_left₀ r two_ne_zero] at hcap
  refine ⟨fun D' hD' => ?_, fun y hy t ht => ?_⟩
  · let f : φ.Carrier → (F.regularPartSpacetime hI hIn hcompat).slice
        ((F.regularPartSpacetime hI hIn hcompat).time (φ.toRegularPartChart (c, ⟨t₀, hT⟩))) :=
      fun y => ⟨φ.toRegularPartChart (y, ⟨t₀, hT⟩), rfl⟩
    have hf : Continuous f :=
      (φ.toRegularPartChart.continuous.comp (Continuous.prodMk_left _)).subtype_mk _
    have hK' := hK.image hf
    refine hK'.of_isClosed_subset isClosed_closure (closure_minimal ?_ hK'.isClosed)
    intro z hz
    obtain ⟨y, hy, hyz⟩ := hcap ((F.regularPartSpacetime hI hIn hcompat).sliceBall_mono _
      hD'.le hz)
    exact ⟨y, subset_closure hy, Subtype.ext hyz⟩
  · obtain ⟨q, -, rfl⟩ := hcap hy
    have hto : t ∈ φ.openTimes := hwin ht.1
    have hseg : uIcc t₀ t ⊆ φ.openTimes :=
      ((ordConnected_Ioo (a := t₀ - Tm) (b := t₀ + Tp)).uIcc_subset
        ⟨by linarith, by linarith⟩ ht.1).trans hwin
    exact (RicciFlowSpacetime.survivesTo_chart (𝓢 := F.regularPartSpacetime hI hIn hcompat)
      ⟨φ, rfl⟩ q hT hto hseg).mem_survivalTimes

end Bamler.MetricFlow.RegularChart

end
