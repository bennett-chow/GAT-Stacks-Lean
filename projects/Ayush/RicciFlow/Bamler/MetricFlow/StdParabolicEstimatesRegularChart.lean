/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.RegularChart
import RicciFlow.Bamler.MetricFlow.StdParabolicEstimatesCompact

/-!
# Lemma 9.15(b) at order one in a regular chart

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023: Lemma 9.15
(`Lem_std_par_est`) is applied in Section 9 inside regular charts (Definition 9.11,
`Bamler.MetricFlow.RegularChart`). A chart carries a smooth Ricci flow `IsRicciFlowOn φ.metric
φ.times` on a σ-compact Hausdorff manifold modelled on `ℝⁿ`, whose slices need not be complete.
This file connects the chart data to the statement layer of Lemma 9.15
(`Bamler.StdParabolic.HypB`, `ConclB`) and to the order-one estimate without completeness.

* `RegularChart.isSolutionOn_closed`: for `c < d` in the chart's time interval, the chart flow
  is a DifferentialGeometry solution over `RealTimeInterval.closed c d` (bridge G6).
* `RegularChart.isHeatOn_pullback`: condition (4) of the chart, in the form of the field
  `HypB.heat` (the Levi-Civita family of the chart flow is that of the solution data).
* `RegularChart.conclB_order_one`: Lemma 9.15(b) at order `(1, 0)`, `τ = r²`, for the chart
  flow, from `HypB` and interior regularity, with the constant `gradConstBCompact n`.
* `RegularChart.conclB_order_one_of_heatFlow`: **the Section 9 form.** Let `u` be a heat flow on
  the metric flow over a left-open subinterval `J` of the chart's times, with `|u| ≤ C`, and `v`
  its pullback to the chart. If `[t - r², t] ⊆ [c, d)` for some `c, d ∈ J`, the ball
  `B_{g_t}(x, r)` is relatively compact and `|Rm| ≤ r⁻²` on `P(x; r, -r²)`, then
  `|∇v| ≤ gradConstBCompact n · C / r` on `P(x; r/2, -r²/4)`. Only the curvature bound and the
  relative compactness are geometric input; the regularity of `v` is condition (4). The
  requirement `t < d` with `d ∈ J` excludes the terminal time of a left-open `J = (a, b]`
  (gap G7).
-/

open Set Filter MeasureTheory Topology
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Parabolic (IsHeatOn)
open RicciFlow.Geometry Bamler.StdParabolic
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace Bamler.MetricFlow.RegularChart

universe u

variable {I : Set ℝ} {F : MetricFlow.{u} I} (φ : F.RegularChart)

/-- **Bridge G6 in a regular chart**: for `c < d` in the chart's time interval, the chart flow is
a DifferentialGeometry solution over `RealTimeInterval.closed c d` (carrier `[c, d]`, regular
times `(c, d)`). -/
theorem isSolutionOn_closed {c d : ℝ} (hc : c ∈ φ.times) (hd : d ∈ φ.times) (hcd : c < d) :
    IsSolutionOn (toSolutionOn φ.metric (RealTimeInterval.closed c d hcd.le)) :=
  φ.isRicciFlowOn.isSolutionOn_closed_of_ordConnected φ.ordConnected_times hc hd hcd

/-- **Condition (4) in the form of `HypB.heat`**: a uniformly bounded heat flow over a left-open
subinterval `J` of the chart's times pulls back to a solution of the heat equation of the chart
flow's solution data over any time interval `D`, on every `[c, d] ⊆ J`. -/
theorem isHeatOn_pullback (D : RealTimeInterval) {J : Set ℝ} (hJ : J ⊆ φ.times)
    (hJo : J.OrdConnected) (hleft : ∀ t ∈ J, ∃ s ∈ J, s < t)
    (u : (F.restrict (hJ.trans φ.times_subset)).HeatFlow) (hu : ∃ C : ℝ, ∀ t y, |u.value t y| ≤ C)
    (v : ℝ → φ.Carrier → ℝ)
    (hv : ∀ (t : ℝ) (ht : t ∈ J) (y : φ.Carrier), v t y = u.value ⟨t, ht⟩ (φ.slice ⟨t, hJ ht⟩ y))
    {c d : ℝ} (hc : c ∈ J) (hd : d ∈ J) (hcd : c ≤ d) :
    IsHeatOn (RealTimeInterval.closed c d hcd) (flowG (toSolutionOn φ.metric D)) v :=
  φ.heat J hJ hJo hleft u hu v hv c hc d hd hcd

/-- **Lemma 9.15(b) at order `(1, 0)`, `τ = r²`, in a regular chart.** For `c < d` in the chart's
time interval with `c ≤ t - r² ≤ t < d`, under `HypB` for the chart flow's solution data over
`[c, d]` and interior regularity of the solution on `(t - r², t]`,
`|∇u| ≤ gradConstBCompact n · A r⁻¹` on `P(x; r/2, -r²/4)`. -/
theorem conclB_order_one {c d : ℝ} (hc : c ∈ φ.times) (hd : d ∈ φ.times) (hcd : c < d)
    {Du : RealTimeInterval} {v : ℝ → φ.Carrier → ℝ} {x : φ.Carrier} {t r A α : ℝ}
    (h : HypB (toSolutionOn φ.metric (RealTimeInterval.closed c d hcd.le)) Du v x t r (r ^ 2)
      A α)
    (htc : c ≤ t - r ^ 2) (htd : t < d) (hregu : Ioc (t - r ^ 2) t ⊆ Du.regular) :
    ConclB (toSolutionOn φ.metric (RealTimeInterval.closed c d hcd.le)) v x t r (r ^ 2) A
      (gradConstBCompact φ.dim) 1 0 := by
  have h1 := conclB_order_one_of_isRicciFlowOn φ.isRicciFlowOn hcd
    (φ.ordConnected_times.out hc hd) h htc htd hregu
  rwa [finrank_euclideanSpace_fin] at h1

/-- **Lemma 9.15(b) at order `(1, 0)` for pulled-back heat flows in a regular chart.** Let `u` be
a heat flow on the metric flow over a left-open subinterval `J` of the chart's times with
`|u| ≤ C`, and `v` its pullback to the chart. Let `c < d` in `J` with `c ≤ t - r²` and `t < d`.
If `B_{g_t}(x, r)` is relatively compact and `|Rm| ≤ r⁻²` on `P(x; r, -r²)`, then
`|∇v| ≤ gradConstBCompact n · C r⁻¹` on `P(x; r/2, -r²/4)`. Since `t < d ∈ J`, the terminal
time of a left-open `J = (a, b]` is excluded (gap G7). -/
theorem conclB_order_one_of_heatFlow {J : Set ℝ} (hJ : J ⊆ φ.times) (hJo : J.OrdConnected)
    (hleft : ∀ t ∈ J, ∃ s ∈ J, s < t) (u : (F.restrict (hJ.trans φ.times_subset)).HeatFlow)
    {C : ℝ} (hu : ∀ t y, |u.value t y| ≤ C) (v : ℝ → φ.Carrier → ℝ)
    (hv : ∀ (t : ℝ) (ht : t ∈ J) (y : φ.Carrier), v t y = u.value ⟨t, ht⟩ (φ.slice ⟨t, hJ ht⟩ y))
    {c d : ℝ} (hc : c ∈ J) (hd : d ∈ J) (hcd : c < d) {x : φ.Carrier} {t r : ℝ} (hr : 0 < r)
    (htc : c ≤ t - r ^ 2) (htd : t < d)
    (hball : IsCompact (closure {y | riemannianEDistOf (φ.metric t) x y < ENNReal.ofReal r}))
    (hcurv : ∀ p ∈ parabolicNbhd φ.metric x t r (-(r ^ 2)),
      curvDerivNorm 0 (φ.metric p.1) p.2 ≤ (r ^ 2)⁻¹) :
    ConclB (toSolutionOn φ.metric (RealTimeInterval.closed c d hcd.le)) v x t r (r ^ 2) C
      (gradConstBCompact φ.dim) 1 0 := by
  have hcar : Icc (t - r ^ 2) t ⊆ Icc c d := fun _ hs => ⟨htc.trans hs.1, hs.2.trans htd.le⟩
  have hreg : Ioc (t - r ^ 2) t ⊆ Ioo c d := fun _ hs => ⟨htc.trans_lt hs.1, hs.2.trans_lt htd⟩
  have hB : HypB (toSolutionOn φ.metric (RealTimeInterval.closed c d hcd.le))
      (RealTimeInterval.closed c d hcd.le) v x t r (r ^ 2) C 0 :=
    { r_pos := hr
      tau_pos := pow_pos hr 2
      tau_le := le_rfl
      isCompact_closure := hball
      volume_ge := by simp
      carrier := hcar
      regular := Ioo_subset_Ioc_self.trans hreg
      curvature := hcurv
      heat := φ.isHeatOn_pullback _ hJ hJo hleft u ⟨C, hu⟩ v hv hc hd hcd.le
      heat_carrier := hcar
      heat_regular := Ioo_subset_Ioc_self.trans hreg
      bound := by
        rintro ⟨s, y⟩ ⟨hs, -⟩
        rw [uIcc_of_ge (by nlinarith [sq_nonneg r])] at hs
        have hsJ : s ∈ J := hJo.out hc hd (hcar ⟨by linarith [hs.1], hs.2⟩)
        change |v s y| ≤ C
        rw [hv s hsJ y]
        exact hu _ _ }
  exact φ.conclB_order_one (hJ hc) (hJ hd) hcd hB htc htd hreg

end Bamler.MetricFlow.RegularChart
