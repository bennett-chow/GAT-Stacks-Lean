/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ChartRealizationProof
import RicciFlow.Bamler.MetricFlow.ChartRealizationFlows
import RicciFlow.Bamler.MetricFlow.ChartRealizationMargin
import RicciFlow.Bamler.MetricFlow.RegularPartKernelSpeedBProp916

/-!
# Consumers of `UnscathedChartRealizationK` without the hypothesis

Companion of `RicciFlow.Bamler.MetricFlow.ChartRealizationProof` (lane FB-9 of the flow-box plan,
scout S-FLOWBOX). Now that `UnscathedChartRealizationK` is a theorem (`unscathedChartRealizationK`),
its consumers hold without it, and the bridges of Section 9 to the chart forms of Lemma 9.19(b)
and Proposition 9.16(b) close (R-AIR5's advisory A1).

## Main results

The hypothesis-free forms of the consumers of `UnscathedChartRealizationK` (each a one-line
application of `unscathedChartRealizationK`):
- `SmoothConvergence.chartRealizationK`: the named statement `ChartRealizationK` of IC-32
  (Definition 9.20 realized in regular charts), via
  `chartRealizationK_of_unscathedChartRealization`.
- `SmoothConvergence.Witness.exists_localFlowLimit_unconditional`: the IC-32 corollary, from
  Definition 9.20 to a local smooth limit, via
  `Witness.exists_localFlowLimit_of_unscathedChartRealization`.
- `SmoothConvergence.Witness.exists_chartFlows_window_unconditional` and
  `SmoothConvergence.Witness.eventually_exists_chart_bounds_window_unconditional`: IC-62's chart
  realization along a subsequence keeping the chart window (Air's CP-1 core) and its eventual
  form, via `Witness.exists_chartFlows_window` and `Witness.eventually_exists_chart_bounds_window`
  (R-FB9's advisory A2).
- `RegularChart.exists_kernelSpeedChart_of_unscathed_unconditional` and
  `RegularChart.exists_kernelSpeedChart_of_unscathed_of_le_unconditional`: the chart bridges to
  Lemma 9.19(a) (R-AIR3 AD-2), with the strict and the exact unscathed window.

The bridges at the bottom time (R-AIR5 A1):
- `RegularChart.IsChartOver.mem_openTimes_of_lt`: a chart over `P(x; A, -T⁻, T⁺)`, `T⁺ ≥ 0`, is
  admissible (`t₁ ∈ ψ.openTimes`) at every `t₁ ∈ I` with `t(x) - T⁻ < t₁ ≤ t(x)` (R-AIR5's
  `mem_openTimes_of_isChartOver`).
- `RegularChart.exists_kernelSpeedChart_mem_openTimes_of_unscathed`: the kernel-speed bridge at
  the exact window `t(x) - T ≤ t₁`, with `t₁ ∈ ψ.openTimes` added to the conclusion.
- `RegularChart.exists_mem_image_ball_edist_le_mul_sqrt_of_isUnscathed`: **Proposition 9.16(b)
  from an unscathed `P(x; r, -T)`**, `t(x) - T ≤ t₁` (in particular the journal window
  `T = t(x) - t₁`), at scale `r/2`, with `c = c(H)/4` and `C = C(H)` (after R-AIR5's
  `prop916b_of_unscathed`).
- `RegularChart.exists_slice_eq_edist_le_mul_sqrt_of_isUnscathed`: **Lemma 9.19(b)**,
  dimension-free, from an unscathed `P(x; r, -T)` in the same way.

Their paper form, with the `H`-centre hypothesis at the survival point `x(t₁)`, is
`RegularChart.exists_isRegularPoint_edist_le_mul_sqrt_of_isUnscathed`
(`ChartRealizationProofPaper`).

## The window

A chart over the unscathed `P(x; r, -T)` itself is admissible only at times `t₁ > t(x) - T`
(`mem_openTimes_of_lt`): chart intervals are relatively open, and the window of `IsChartOver` is
open. At the journal window `T = t(x) - t₁` the bottom time is `t(x) - T`, so the chart over
`P(x; r, -T)` does not cover it. It is covered through the survival margin
`IsUnscathed.exists_margin` (lane A1): `P(x; 3r/4, -T')` is unscathed for some `T' > T`, and a
chart over it has `t₁ > t(x) - T'`, compact closures at `r/2 < 3r/4` and the curvature bound on
the chart neighbourhood at scale `r/2` (`IsChartOver.kernelSpeed_of_lt`). Without this margin the
exact journal window is not covered. Air's bundled Proposition 9.16
(`RegularChart.exists_kernel_speed_bounds_of_isHConcentrated`, IC-59: `∃ c C, … ∀ A, ∃ Ca, …`) is
not restated here.
-/

open Set Filter MeasureTheory Topology
open MeasureTheory.ProbabilityMeasure
open DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

namespace Bamler.MetricFlow

open RicciFlow.Geometry RicciFlow.Geometry.LocalFlowLimitAdapter

universe u v

namespace SmoothConvergence

/-- **`ChartRealizationK` holds** (the named statement of IC-32: Definition 9.20 is realized in
regular charts). `chartRealizationK_of_unscathedChartRealization` applied to
`unscathedChartRealizationK`. -/
theorem chartRealizationK : ChartRealizationK.{u, v} :=
  chartRealizationK_of_unscathedChartRealization.{u, v} unscathedChartRealizationK.{u}

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ}
  {hI : ∀ o, (P o).times.OrdConnected} {hIn : ∀ o, (P o).times.Nontrivial}
  {hcompat : RegularPartsCompatible P} {xInf : (P none).flow.SpaceTime}

/-- **From Definition 9.20 to a local smooth limit, without hypothesis** (the IC-32 corollary
`Witness.exists_localFlowLimit`, whose hypothesis `ChartRealizationK` is now a theorem). In the
setting of Section 9.4, let the convergence be smooth at `x_∞` (witness `w`) with
`t(x_∞) < sup I^∞`. Then there are a dimension `n`, `r, α > 0`, a subsequence `φ₀` and regular
charts of `X^{φ₀ k}` through `x_{φ₀ k}` whose chart flows `c k` satisfy the bounds of
Definition 9.20; if `n ≠ 0`, the chart flows restricted to the base balls and shifted in time
subconverge locally smoothly on the two-sided window `[-r²/3, r²/3]` (`LocalFlowLimit`).
`Witness.exists_localFlowLimit_of_unscathedChartRealization` applied to
`unscathedChartRealizationK`. -/
theorem Witness.exists_localFlowLimit_unconditional {H : ℝ≥0} (hS : Setting P C J H)
    (w : Witness C J hI hIn hcompat xInf) (hlt : ∃ s ∈ I none, (xInf.time : ℝ) < s) :
    ∃ (n : ℕ) (r : ℝ) (hr : 0 < r) (α : ℝ), 0 < α ∧ ∃ (φ₀ : ℕ → ℕ) (c : ℕ → ChartFlow.{u} n),
      StrictMono φ₀ ∧
      (∀ k, (c k).Bounds r α ∧ ∃ (ψ : (P (some (φ₀ k))).flow.RegularChart) (hn : ψ.dim = n)
        (y : ψ.Carrier) (ht : ((w.point (φ₀ k)).time : ℝ) ∈ ψ.times),
        ψ.toSpaceTime (y, ⟨_, ht⟩) = w.point (φ₀ k) ∧
          c k = (ψ.toChartFlow y (w.point (φ₀ k)).time).castDim hn) ∧
      (n ≠ 0 → Nonempty (LocalFlowLimit
        (M := fun k => baseBall (c k).metric (c k).time (c k).point r)
        (fun k => (ballSolution (c k).metric (c k).time (c k).point r (r ^ 2)
          (pow_pos hr 2)).base.metric)
        (fun k => baseBallCenter (c k).metric (c k).time (c k).point hr)
        (neg_lt_div_three (pow_pos hr 2)) (terminalRadius n r / 8)
        (3 * terminalRadius n r / 2))) :=
  Witness.exists_localFlowLimit_of_unscathedChartRealization unscathedChartRealizationK hS w hlt

/-- **Chart realization along a subsequence, keeping the chart window, without hypothesis** (the
statement of IC-62's `Witness.exists_chartFlows_window`, Air's CP-1 core, with its hypothesis
`UnscathedChartRealizationK` deleted; that hypothesis is now the theorem
`unscathedChartRealizationK`). In the setting of Section 9.4, let `w` be a witness of smooth
convergence at `x_∞` with `t(x_∞) < sup I^∞`. Then there are a dimension `n`, `r, α > 0` and a
strictly increasing `φ₀` such that every `x_{φ₀ k}` is `ψ(y_k, t(x_{φ₀ k}))` for a regular chart
`ψ` of `X^{φ₀ k}` of dimension `n`, whose chart flow at `(y_k, t(x_{φ₀ k}))` satisfies the bounds
of Definition 9.20 at `(r, α)`, and whose chart interval has
`[t(x_{φ₀ k}) - r², t(x_{φ₀ k}) + r²]` in its relative interior. `Witness.exists_chartFlows_window`
applied to `unscathedChartRealizationK`. -/
theorem Witness.exists_chartFlows_window_unconditional {H : ℝ≥0} (hS : Setting P C J H)
    (w : Witness C J hI hIn hcompat xInf) (hlt : ∃ s ∈ I none, (xInf.time : ℝ) < s) :
    ∃ (n : ℕ) (r α : ℝ), 0 < r ∧ 0 < α ∧ ∃ φ₀ : ℕ → ℕ, StrictMono φ₀ ∧ ∀ k,
      ∃ (ψ : (P (some (φ₀ k))).flow.RegularChart) (hn : ψ.dim = n) (yk : ψ.Carrier)
        (ht : ((w.point (φ₀ k)).time : ℝ) ∈ ψ.times),
        ψ.toSpaceTime (yk, ⟨_, ht⟩) = w.point (φ₀ k) ∧
          ((ψ.toChartFlow yk (w.point (φ₀ k)).time).castDim hn).Bounds r α ∧
          Icc (((w.point (φ₀ k)).time : ℝ) - r ^ 2) ((w.point (φ₀ k)).time + r ^ 2) ⊆
            ψ.openTimes :=
  Witness.exists_chartFlows_window unscathedChartRealizationK hS w hlt

/-- **Steps (3), (4) and (6) for each large `k`, with the chart window, without hypothesis** (the
statement of IC-62's `Witness.eventually_exists_chart_bounds_window` with its hypothesis
`UnscathedChartRealizationK` deleted). In the setting of Section 9.4, let `w` be a witness of
smooth convergence at `x_∞` with `t(x_∞) < sup I^∞`, and `r` the witness scale. There are
`ρ, β > 0` such that for large `k` some regular chart `ψ` of `X^k` with `ψ(y, t(x_k)) = x_k`, of
dimension `d ≤ ⌊H/4⌋`, has its chart flow at `(y, t(x_k))` satisfying the bounds of
Definition 9.20 at scale `ρ` with volume constant `ballVolumeConstant d r β (ρ/2)`, and has
`[t(x_k) - ρ², t(x_k) + ρ²]` in the relative interior of its chart interval.
`Witness.eventually_exists_chart_bounds_window` applied to `unscathedChartRealizationK`. -/
theorem Witness.eventually_exists_chart_bounds_window_unconditional {H : ℝ≥0}
    (hS : Setting P C J H) (w : Witness C J hI hIn hcompat xInf)
    (hlt : ∃ s ∈ I none, (xInf.time : ℝ) < s) :
    ∃ ρ β : ℝ, 0 < ρ ∧ 0 < β ∧ ∀ᶠ k in atTop, ∃ d ∈ Finset.range (⌊(H : ℝ) / 4⌋₊ + 1),
      ∃ (ψ : (P (some k)).flow.RegularChart) (hn : ψ.dim = d) (y : ψ.Carrier)
        (ht : ((w.point k).time : ℝ) ∈ ψ.times),
        ψ.toSpaceTime (y, ⟨_, ht⟩) = w.point k ∧
          ((ψ.toChartFlow y (w.point k).time).castDim hn).Bounds ρ
            (ChartRealization.ballVolumeConstant d w.scale β (ρ / 2)) ∧
          Icc (((w.point k).time : ℝ) - ρ ^ 2) ((w.point k).time + ρ ^ 2) ⊆ ψ.openTimes :=
  Witness.eventually_exists_chart_bounds_window unscathedChartRealizationK hS w hlt

end SmoothConvergence

section Bridges

variable {I : Set ℝ}

/-- **The bridge to Lemma 9.19(a), without hypothesis** (R-AIR3 AD-2; the hypothesis-free form of
`RegularChart.exists_kernelSpeedChart_of_unscathed`): let the backward parabolic neighbourhood
`P(x; r, -T)` of a regular point `x` (time `t₂ = t(x)`) be unscathed in `R`, `t₁ ≤ t₂` a time of
`I` with `t₂ - T < t₁`, `|Rm| ≤ r⁻²` on `P(x; r, -(t₂ - t₁))` and `t₂ - t₁ ≤ A r²`. Then some
regular chart `ψ` has `t₁, t₂` as chart times and `x = ψ(p, t₂)`, and satisfies the hypotheses of
`RegularChart.exists_wassersteinOnePrimal_dirac_kernel_le_mul_sqrt` with `(r, A) ↦ (r/2, 4A)`. -/
theorem RegularChart.exists_kernelSpeedChart_of_unscathed_unconditional (F : MetricFlow.{u} I)
    (hI : I.OrdConnected) (hIn : I.Nontrivial)
    (hcompat : ∀ φ ψ : F.RegularChart, φ.toRegularPartChart.Compatible ψ.toRegularPartChart)
    (x : F.regularPart) {r T A : ℝ} (hr : 0 < r)
    (hunsc : (F.regularPartSpacetime hI hIn hcompat).IsUnscathed x r T 0) (t₁ : I)
    (h₁₂ : t₁ ≤ (x : F.SpaceTime).time) (hT : ((x : F.SpaceTime).time : ℝ) - T < t₁)
    (hRm : (F.regularPartSpacetime hI hIn hcompat).RmBoundedOn
      ((F.regularPartSpacetime hI hIn hcompat).parabolicNbhd x r
        ((x : F.SpaceTime).time - t₁) 0) (r ^ 2)⁻¹)
    (hA : ((x : F.SpaceTime).time : ℝ) - t₁ ≤ A * r ^ 2) :
    ∃ (ψ : F.RegularChart) (p : ψ.Carrier) (_ : (t₁ : ℝ) ∈ ψ.times)
      (h₂ : ((x : F.SpaceTime).time : ℝ) ∈ ψ.times),
      ψ.toSpaceTime (p, ⟨_, h₂⟩) = x ∧
      IsCompact (closure {y | riemannianEDistOf (ψ.metric (x : F.SpaceTime).time) p y <
        ENNReal.ofReal (r / 2)}) ∧
      (∀ z ∈ StdParabolic.parabolicNbhd ψ.metric p (x : F.SpaceTime).time (r / 2)
          (-(((x : F.SpaceTime).time : ℝ) - t₁)),
        curvDerivNorm 0 (ψ.metric z.1) z.2 ≤ ((r / 2) ^ 2)⁻¹) ∧
      ((x : F.SpaceTime).time : ℝ) - t₁ ≤ 4 * A * (r / 2) ^ 2 :=
  RegularChart.exists_kernelSpeedChart_of_unscathed unscathedChartRealizationK F hI hIn hcompat x
    hr hunsc t₁ h₁₂ hT hRm hA

/-- **The bridge to Lemma 9.19(a) at the exact unscathed window, without hypothesis** (the
hypothesis-free form of `RegularChart.exists_kernelSpeedChart_of_unscathed_of_le`): as
`exists_kernelSpeedChart_of_unscathed_unconditional` with `t₂ - T < t₁` weakened to
`t₂ - T ≤ t₁` (for `T = t₂ - t₁` this is the hypothesis of journal Proposition 9.19). -/
theorem RegularChart.exists_kernelSpeedChart_of_unscathed_of_le_unconditional
    (F : MetricFlow.{u} I) (hI : I.OrdConnected) (hIn : I.Nontrivial)
    (hcompat : ∀ φ ψ : F.RegularChart, φ.toRegularPartChart.Compatible ψ.toRegularPartChart)
    (x : F.regularPart) {r T A : ℝ} (hr : 0 < r)
    (hunsc : (F.regularPartSpacetime hI hIn hcompat).IsUnscathed x r T 0) (t₁ : I)
    (h₁₂ : t₁ ≤ (x : F.SpaceTime).time) (hT : ((x : F.SpaceTime).time : ℝ) - T ≤ t₁)
    (hRm : (F.regularPartSpacetime hI hIn hcompat).RmBoundedOn
      ((F.regularPartSpacetime hI hIn hcompat).parabolicNbhd x r
        ((x : F.SpaceTime).time - t₁) 0) (r ^ 2)⁻¹)
    (hA : ((x : F.SpaceTime).time : ℝ) - t₁ ≤ A * r ^ 2) :
    ∃ (ψ : F.RegularChart) (p : ψ.Carrier) (_ : (t₁ : ℝ) ∈ ψ.times)
      (h₂ : ((x : F.SpaceTime).time : ℝ) ∈ ψ.times),
      ψ.toSpaceTime (p, ⟨_, h₂⟩) = x ∧
      IsCompact (closure {y | riemannianEDistOf (ψ.metric (x : F.SpaceTime).time) p y <
        ENNReal.ofReal (r / 2)}) ∧
      (∀ z ∈ StdParabolic.parabolicNbhd ψ.metric p (x : F.SpaceTime).time (r / 2)
          (-(((x : F.SpaceTime).time : ℝ) - t₁)),
        curvDerivNorm 0 (ψ.metric z.1) z.2 ≤ ((r / 2) ^ 2)⁻¹) ∧
      ((x : F.SpaceTime).time : ℝ) - t₁ ≤ 4 * A * (r / 2) ^ 2 :=
  RegularChart.exists_kernelSpeedChart_of_unscathed_of_le unscathedChartRealizationK F hI hIn
    hcompat x hr hunsc t₁ h₁₂ hT hRm hA

variable {F : MetricFlow.{u} I}

/-- **A chart over `P` is admissible strictly inside the window** (R-AIR5 A1; R-AIR5's
`mem_openTimes_of_isChartOver`): if `ψ` is a chart over `P(x; A, -T⁻, T⁺)` with `T⁺ ≥ 0`, every
time `t₁ ∈ I` with `t(x) - T⁻ < t₁ ≤ t(x)` lies in `ψ.openTimes`. At `t₁ = t(x)` this is
`IsChartOver.mem_openTimes`; below, `t₁` lies in the open window, which is open in `I` and inside
the chart interval. -/
theorem RegularChart.IsChartOver.mem_openTimes_of_lt {hI : I.OrdConnected} {hIn : I.Nontrivial}
    {hcompat : ∀ φ ψ : F.RegularChart, φ.toRegularPartChart.Compatible ψ.toRegularPartChart}
    {ψ : F.RegularChart} {y : ψ.Carrier} {x : F.regularPart} {A Tm Tp : ℝ}
    (hψ : ψ.IsChartOver hI hIn hcompat y x A Tm Tp) (hTp : 0 ≤ Tp) {t₁ : ℝ} (ht₁ : t₁ ∈ I)
    (hlo : ((x : F.SpaceTime).time : ℝ) - Tm < t₁) (hhi : t₁ ≤ (x : F.SpaceTime).time) :
    t₁ ∈ ψ.openTimes := by
  rcases eq_or_lt_of_le hhi with h | h
  · rw [h]
    exact hψ.mem_openTimes
  have hmem : t₁ ∈ Ioo (((x : F.SpaceTime).time : ℝ) - Tm) ((x : F.SpaceTime).time + Tp) :=
    ⟨hlo, by linarith⟩
  exact ⟨hψ.window ⟨hmem, ht₁⟩, mem_nhdsWithin.2 ⟨_, isOpen_Ioo, hmem, hψ.window⟩⟩

/-- **The bridge to Lemma 9.19(a) at the exact unscathed window, admissible at the bottom time**
(R-AIR5 A1). Let `P(x; r, -T)` be unscathed in `R` (`t₂ = t(x)`), `t₁ ≤ t₂` a time of `I` with
`t₂ - T ≤ t₁` (in particular `T = t₂ - t₁`), `|Rm| ≤ r⁻²` on `P(x; r, -(t₂ - t₁))` and
`t₂ - t₁ ≤ A r²`. Then some regular chart `ψ` through `x = ψ(p, t₂)` has `t₁` as a chart time
with `t₁ ∈ ψ.openTimes`, the closure of `B_{g'_{t₂}}(p, r/2)` compact, `|Rm| ≤ (r/2)⁻²` on the
chart neighbourhood `P(p; r/2, -(t₂ - t₁))` and `t₂ - t₁ ≤ 4A (r/2)²`. The chart is the one over
the margin neighbourhood `P(x; 3r/4, -T')`, `T' > T` (`IsUnscathed.exists_margin`), for which
`t₂ - T' < t₁` (`IsChartOver.kernelSpeed_of_lt`, `IsChartOver.mem_openTimes_of_lt`). -/
theorem RegularChart.exists_kernelSpeedChart_mem_openTimes_of_unscathed (F : MetricFlow.{u} I)
    (hI : I.OrdConnected) (hIn : I.Nontrivial)
    (hcompat : ∀ φ ψ : F.RegularChart, φ.toRegularPartChart.Compatible ψ.toRegularPartChart)
    (x : F.regularPart) {r T A : ℝ} (hr : 0 < r)
    (hunsc : (F.regularPartSpacetime hI hIn hcompat).IsUnscathed x r T 0) (t₁ : I)
    (h₁₂ : t₁ ≤ (x : F.SpaceTime).time) (hT : ((x : F.SpaceTime).time : ℝ) - T ≤ t₁)
    (hRm : (F.regularPartSpacetime hI hIn hcompat).RmBoundedOn
      ((F.regularPartSpacetime hI hIn hcompat).parabolicNbhd x r
        ((x : F.SpaceTime).time - t₁) 0) (r ^ 2)⁻¹)
    (hA : ((x : F.SpaceTime).time : ℝ) - t₁ ≤ A * r ^ 2) :
    ∃ (ψ : F.RegularChart) (p : ψ.Carrier) (_ : (t₁ : ℝ) ∈ ψ.times)
      (h₂ : ((x : F.SpaceTime).time : ℝ) ∈ ψ.times),
      ψ.toSpaceTime (p, ⟨_, h₂⟩) = x ∧ (t₁ : ℝ) ∈ ψ.openTimes ∧
      IsCompact (closure {y | riemannianEDistOf (ψ.metric (x : F.SpaceTime).time) p y <
        ENNReal.ofReal (r / 2)}) ∧
      (∀ z ∈ StdParabolic.parabolicNbhd ψ.metric p (x : F.SpaceTime).time (r / 2)
          (-(((x : F.SpaceTime).time : ℝ) - t₁)),
        curvDerivNorm 0 (ψ.metric z.1) z.2 ≤ ((r / 2) ^ 2)⁻¹) ∧
      ((x : F.SpaceTime).time : ℝ) - t₁ ≤ 4 * A * (r / 2) ^ 2 := by
  obtain ⟨T', hT', hunsc'⟩ := hunsc.exists_margin (A' := 3 * r / 4) (by linarith)
  obtain ⟨ψ, p, hψ⟩ :=
    unscathedChartRealizationK F hI hIn hcompat x (3 * r / 4) T' 0 (by positivity) hunsc'
  obtain ⟨h₁, hc, hcurv, hA'⟩ :=
    hψ.kernelSpeed_of_lt hr (by linarith) t₁ h₁₂ (by linarith) hRm hA
  exact ⟨ψ, p, h₁, hψ.time_mem, hψ.apply_eq,
    hψ.mem_openTimes_of_lt le_rfl t₁.2 (by linarith) h₁₂, hc, hcurv, hA'⟩

end Bridges

/-- **Proposition 9.16(b) from an unscathed neighbourhood** (Bamler, Inventiones 2023,
`Prop_HK_regular`, assertion (b); R-AIR5 A1, after R-AIR5's `prop916b_of_unscathed`). For `H`
there are `c, C > 0` with the following property. Let `𝒳` be an `H`-concentrated, almost always
intrinsic metric flow over a left-open interval `I` with compatible regular charts, `x` a regular
point of time `t₂ = t(x)`, `r > 0`, `P(x; r, -T)` unscathed in `R`, and `t₁ ≤ t₂` a time of `I`
with `t₂ - T ≤ t₁` (for `T = t₂ - t₁` the journal hypothesis), `|Rm| ≤ r⁻²` on
`P(x; r, -(t₂ - t₁))` and `t₂ - t₁ ≤ c r²`. Then some regular chart `ψ` through `x = ψ(p, t₂)`
is admissible at `t₁`, and whenever `x(t₁) = ψ_{t₁}(p)` is an `H`-center of `y ∈ X_{t₂}`,
`y ∈ ψ_{t₂}(B_{g'_{t₂}}(p, r/2))` and `d_{t₂}(x, y) ≤ C √(t₂ - t₁)`. Air's chart form
`exists_mem_image_ball_edist_le_mul_sqrt_of_isHCenter_of_isHConcentrated` at scale `r/2`, on the
chart of `exists_kernelSpeedChart_mem_openTimes_of_unscathed`; `c` is a quarter of Air's `c(H)`. -/
theorem RegularChart.exists_mem_image_ball_edist_le_mul_sqrt_of_isUnscathed (H : ℝ≥0) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ {I : Set ℝ} (F : MetricFlow.{u} I) (hI : I.OrdConnected) (hIn : I.Nontrivial)
        (hcompat : ∀ φ ψ : F.RegularChart, φ.toRegularPartChart.Compatible ψ.toRegularPartChart),
        (∀ t ∈ I, ∃ s ∈ I, s < t) → F.IsHConcentrated H → F.IsAlmostAlwaysIntrinsic →
        ∀ (x : F.regularPart) {r T : ℝ}, 0 < r →
        (F.regularPartSpacetime hI hIn hcompat).IsUnscathed x r T 0 →
        ∀ (t₁ : I) (h₁₂ : t₁ ≤ (x : F.SpaceTime).time),
        ((x : F.SpaceTime).time : ℝ) - T ≤ t₁ →
        (F.regularPartSpacetime hI hIn hcompat).RmBoundedOn
          ((F.regularPartSpacetime hI hIn hcompat).parabolicNbhd x r
            ((x : F.SpaceTime).time - t₁) 0) (r ^ 2)⁻¹ →
        ((x : F.SpaceTime).time : ℝ) - t₁ ≤ c * r ^ 2 →
        ∃ (ψ : F.RegularChart) (p : ψ.Carrier) (h₁ : (t₁ : ℝ) ∈ ψ.times)
          (h₂ : ((x : F.SpaceTime).time : ℝ) ∈ ψ.times),
          ψ.toSpaceTime (p, ⟨_, h₂⟩) = x ∧ (t₁ : ℝ) ∈ ψ.openTimes ∧
          ∀ y : F.Slice (x : F.SpaceTime).time,
            F.IsHCenter H t₁ (x : F.SpaceTime).time h₁₂ y (ψ.slice ⟨t₁, h₁⟩ p) →
            y ∈ ψ.slice ⟨_, h₂⟩ ''
                {q | riemannianEDistOf (ψ.metric (x : F.SpaceTime).time) p q <
                  ENNReal.ofReal (r / 2)} ∧
              edist (ψ.slice ⟨_, h₂⟩ p) y ≤
                ENNReal.ofReal (C * Real.sqrt (((x : F.SpaceTime).time : ℝ) - t₁)) := by
  obtain ⟨c, C, hc, hC, hb⟩ :=
    RegularChart.exists_mem_image_ball_edist_le_mul_sqrt_of_isHCenter_of_isHConcentrated.{u} H
  refine ⟨c / 4, C, by positivity, hC, ?_⟩
  intro I F hI hIn hcompat hIl hH hai x r T hr hunsc t₁ h₁₂ hT hRm hA
  obtain ⟨ψ, p, h₁, h₂, hx, hopen, hcpt, hcurv, hA'⟩ :=
    RegularChart.exists_kernelSpeedChart_mem_openTimes_of_unscathed F hI hIn hcompat x hr hunsc t₁
      h₁₂ hT hRm hA
  have hT' : ((x : F.SpaceTime).time : ℝ) - t₁ ≤ c * (r / 2) ^ 2 := hA'.trans_eq (by ring)
  exact ⟨ψ, p, h₁, h₂, hx, hopen, fun y hy =>
    hb F hI hIl hH hai ψ p t₁ _ h₁ h₂ h₁₂ hopen (half_pos hr) hT' hcpt hcurv y hy⟩

/-- **Lemma 9.19(b) from an unscathed neighbourhood, dimension-free constants** (Bamler,
Inventiones 2023, `Lem_HK_regular_weak`, assertion (b); R-AIR5 A1). With the hypotheses of
`exists_mem_image_ball_edist_le_mul_sqrt_of_isUnscathed`, some regular chart `ψ` through
`x = ψ(p, t₂)` is admissible at `t₁`, and whenever `ψ_{t₁}(p)` is an `H`-center of `y ∈ X_{t₂}`,
there is a chart point `q` with `ψ_{t₂}(q) = y`, `d_{g'_{t₂}}(p, q) < (99/100)(r/2)`,
`d_{g'_{t₂}}(p, q) ≤ C √(t₂ - t₁)` and `d_{t₂}(x, y) ≤ C √(t₂ - t₁)`. Air's chart form
`exists_slice_eq_edist_le_mul_sqrt_of_isHCenter_of_isHConcentrated` at scale `r/2`, on the chart
of `exists_kernelSpeedChart_mem_openTimes_of_unscathed`; `c` is a quarter of Air's `c(H)`. -/
theorem RegularChart.exists_slice_eq_edist_le_mul_sqrt_of_isUnscathed (H : ℝ≥0) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ {I : Set ℝ} (F : MetricFlow.{u} I) (hI : I.OrdConnected) (hIn : I.Nontrivial)
        (hcompat : ∀ φ ψ : F.RegularChart, φ.toRegularPartChart.Compatible ψ.toRegularPartChart),
        (∀ t ∈ I, ∃ s ∈ I, s < t) → F.IsHConcentrated H → F.IsAlmostAlwaysIntrinsic →
        ∀ (x : F.regularPart) {r T : ℝ}, 0 < r →
        (F.regularPartSpacetime hI hIn hcompat).IsUnscathed x r T 0 →
        ∀ (t₁ : I) (h₁₂ : t₁ ≤ (x : F.SpaceTime).time),
        ((x : F.SpaceTime).time : ℝ) - T ≤ t₁ →
        (F.regularPartSpacetime hI hIn hcompat).RmBoundedOn
          ((F.regularPartSpacetime hI hIn hcompat).parabolicNbhd x r
            ((x : F.SpaceTime).time - t₁) 0) (r ^ 2)⁻¹ →
        ((x : F.SpaceTime).time : ℝ) - t₁ ≤ c * r ^ 2 →
        ∃ (ψ : F.RegularChart) (p : ψ.Carrier) (h₁ : (t₁ : ℝ) ∈ ψ.times)
          (h₂ : ((x : F.SpaceTime).time : ℝ) ∈ ψ.times),
          ψ.toSpaceTime (p, ⟨_, h₂⟩) = x ∧ (t₁ : ℝ) ∈ ψ.openTimes ∧
          ∀ y : F.Slice (x : F.SpaceTime).time,
            F.IsHCenter H t₁ (x : F.SpaceTime).time h₁₂ y (ψ.slice ⟨t₁, h₁⟩ p) →
            ∃ q, ψ.slice ⟨_, h₂⟩ q = y ∧
              riemannianEDistOf (ψ.metric (x : F.SpaceTime).time) p q <
                ENNReal.ofReal (99 / 100 * (r / 2)) ∧
              riemannianEDistOf (ψ.metric (x : F.SpaceTime).time) p q ≤
                ENNReal.ofReal (C * Real.sqrt (((x : F.SpaceTime).time : ℝ) - t₁)) ∧
              edist (ψ.slice ⟨_, h₂⟩ p) y ≤
                ENNReal.ofReal (C * Real.sqrt (((x : F.SpaceTime).time : ℝ) - t₁)) := by
  obtain ⟨c, C, hc, hC, hb⟩ :=
    RegularChart.exists_slice_eq_edist_le_mul_sqrt_of_isHCenter_of_isHConcentrated.{u} H
  refine ⟨c / 4, C, by positivity, hC, ?_⟩
  intro I F hI hIn hcompat hIl hH hai x r T hr hunsc t₁ h₁₂ hT hRm hA
  obtain ⟨ψ, p, h₁, h₂, hx, hopen, hcpt, hcurv, hA'⟩ :=
    RegularChart.exists_kernelSpeedChart_mem_openTimes_of_unscathed F hI hIn hcompat x hr hunsc t₁
      h₁₂ hT hRm hA
  have hT' : ((x : F.SpaceTime).time : ℝ) - t₁ ≤ c * (r / 2) ^ 2 := hA'.trans_eq (by ring)
  exact ⟨ψ, p, h₁, h₂, hx, hopen, fun y hy =>
    hb F hI hIl hH hai ψ p t₁ _ h₁ h₂ h₁₂ hopen (half_pos hr) hT' hcpt hcurv y hy⟩

end Bamler.MetricFlow

end
