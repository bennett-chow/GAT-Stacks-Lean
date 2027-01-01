/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ChartRealization
import RicciFlow.Bamler.Spacetime.UnscathedMargin

/-!
# The chart bridge to Proposition 9.19(a) at the exact unscathed window

Companion of `RicciFlow.Bamler.MetricFlow.ChartRealization` (lane A1 of the flow-box plan, scout
S-FLOWBOX §6; R-CRK's review of IC-43, advisory A1). The bridge
`RegularChart.exists_kernelSpeedChart_of_unscathed` asks the unscathed backward neighbourhood
`P(x; r, -T)` to reach strictly below `t₁` (`t₂ - T < t₁`), because the curvature bound is read in
atlas charts, whose time intervals are relatively open. Journal Proposition 9.19 assumes only that
`P(x; r, -(t₂ - t₁))` is unscathed. The margin lemma `IsUnscathed.exists_margin` closes the gap: at
the radius `3r/4` the neighbourhood is unscathed below `t₁`, and a chart of radius `r' > r/2`
still gives the chart hypotheses at scale `r/2`.

## Main results

- `RegularChart.IsChartOver.kernelSpeed_of_lt`: `IsChartOver.kernelSpeed` for a chart over
  `P(x; r', -T')`, `r/2 < r'`, with the curvature bound read on `P(x; r, -(t₂ - t₁))`.
- `RegularChart.exists_kernelSpeedChart_of_forall_isChartOver` (status P, hypothesis inline):
  the bridge for one flow whose unscathed backward neighbourhoods carry charts over them, for an
  unscathed `P(x; r, -T)` with `t₂ - T ≤ t₁` (in particular `T = t₂ - t₁`).
- `RegularChart.exists_kernelSpeedChart_of_unscathed_of_le` (status C, on
  `UnscathedChartRealizationK`): the same for every flow. Its hypotheses are those of
  `exists_kernelSpeedChart_of_unscathed` with `t₂ - T < t₁` weakened to `t₂ - T ≤ t₁`; no
  condition on times of `I` before `t₁` is needed.
-/

open Set Filter Topology
open DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Geometry RicciFlow.Geometry.LocalFlowLimitAdapter
open scoped ENNReal

noncomputable section

namespace Bamler.MetricFlow

universe u

variable {I : Set ℝ} {F : MetricFlow.{u} I}

/-- **The bridge to Lemma 9.19(a) for one chart of smaller radius.** Let `ψ` be a chart over the
backward neighbourhood `P(x; r', -T')` of a regular point `x` of time `t₂ = t(x)`, `x = ψ(p, t₂)`,
with `r/2 < r'`; let `t₁ ≤ t₂` be a time of `I` with `t₂ - T' < t₁`, `|Rm| ≤ r⁻²` on
`P(x; r, -(t₂ - t₁))` (in every atlas chart) and `t₂ - t₁ ≤ A r²`. Then the conclusion of
`RegularChart.IsChartOver.kernelSpeed` holds: `t₁` is a chart time, the closure of
`B_{g'_{t₂}}(p, r/2)` is compact, `|Rm| ≤ (r/2)⁻²` on `P(p; r/2, -(t₂ - t₁))`, and
`t₂ - t₁ ≤ 4A (r/2)²`. The chart radius enters only through the compactness at `r/2 < r'`. -/
theorem RegularChart.IsChartOver.kernelSpeed_of_lt {hI : I.OrdConnected} {hIn : I.Nontrivial}
    {hcompat : ∀ φ ψ : F.RegularChart, φ.toRegularPartChart.Compatible ψ.toRegularPartChart}
    {ψ : F.RegularChart} {p : ψ.Carrier} {x : F.regularPart} {r r' T' A : ℝ}
    (hψ : ψ.IsChartOver hI hIn hcompat p x r' T' 0) (hr : 0 < r) (hr' : r / 2 < r') (t₁ : I)
    (h₁₂ : t₁ ≤ (x : F.SpaceTime).time) (hT : ((x : F.SpaceTime).time : ℝ) - T' < t₁)
    (hRm : (F.regularPartSpacetime hI hIn hcompat).RmBoundedOn
      ((F.regularPartSpacetime hI hIn hcompat).parabolicNbhd x r
        ((x : F.SpaceTime).time - t₁) 0) (r ^ 2)⁻¹)
    (hA : ((x : F.SpaceTime).time : ℝ) - t₁ ≤ A * r ^ 2) :
    ∃ _ : (t₁ : ℝ) ∈ ψ.times,
      IsCompact (closure {y | riemannianEDistOf (ψ.metric (x : F.SpaceTime).time) p y <
        ENNReal.ofReal (r / 2)}) ∧
      (∀ z ∈ StdParabolic.parabolicNbhd ψ.metric p (x : F.SpaceTime).time (r / 2)
          (-(((x : F.SpaceTime).time : ℝ) - t₁)),
        curvDerivNorm 0 (ψ.metric z.1) z.2 ≤ ((r / 2) ^ 2)⁻¹) ∧
      ((x : F.SpaceTime).time : ℝ) - t₁ ≤ 4 * A * (r / 2) ^ 2 := by
  set t : ℝ := ((x : F.SpaceTime).time : ℝ) with ht
  have h₁₂' : (t₁ : ℝ) ≤ t := h₁₂
  have hopen : Icc (t₁ : ℝ) t ⊆ ψ.openTimes := by
    intro s hs
    rcases eq_or_lt_of_le hs.2 with h | h
    · rw [h]
      exact hψ.mem_openTimes
    have hsI : s ∈ I := hI.out t₁.2 (x : F.SpaceTime).time.2 hs
    refine ⟨hψ.window ⟨⟨by linarith [hs.1], by linarith⟩, hsI⟩,
      mem_nhdsWithin.2 ⟨Ioo (t - T') t, isOpen_Ioo, ⟨by linarith [hs.1], h⟩, fun q hq => ?_⟩⟩
    exact hψ.window ⟨⟨hq.1.1, by linarith [hq.1.2]⟩, hq.2⟩
  refine ⟨(hopen ⟨le_rfl, h₁₂'⟩).1, hψ.isCompact_closure (r / 2) hr', ?_,
    hA.trans_eq (by ring)⟩
  rintro ⟨s, z⟩ ⟨hs, hz⟩
  have hs' : s ∈ Icc (t₁ : ℝ) t := by
    rw [show t + -(t - t₁) = t₁ by ring, uIcc_comm, uIcc_of_le h₁₂'] at hs
    exact hs
  refine (ψ.curvDerivNorm_le_of_rmBoundedOn hI hIn hcompat hψ.mem_openTimes hψ.apply_eq hRm
    ⟨by linarith [hs'.1], by linarith [hs'.2]⟩ ((uIcc_subset_Icc ⟨h₁₂', le_rfl⟩ hs').trans hopen)
    (hz.trans_le (ENNReal.ofReal_le_ofReal (by linarith)))).trans ?_
  exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by linarith) (by linarith) 2)

/-- **The bridge to Lemma 9.19(a) at the exact unscathed window, for one flow** (status P; the
per-flow chart realization is an inline hypothesis, not a named statement). Let every unscathed
backward neighbourhood `P(y; A, -T)`, `A > 0`, of the regular part `R` of `F` carry a regular chart
over it. Let `P(x; r, -T)` be unscathed in `R` (`t₂ = t(x)`), `t₁ ≤ t₂` a time of `I` with
`t₂ - T ≤ t₁` (in particular `T = t₂ - t₁`, the hypothesis of journal Proposition 9.19),
`|Rm| ≤ r⁻²` on `P(x; r, -(t₂ - t₁))` and `t₂ - t₁ ≤ A r²`. Then the conclusion of
`RegularChart.exists_kernelSpeedChart_of_unscathed` holds. (The margin lemma at radius `3r/4`
gives an unscathed `P(x; 3r/4, -T')` with `T' > T`; a chart over it serves through
`IsChartOver.kernelSpeed_of_lt`.) -/
theorem RegularChart.exists_kernelSpeedChart_of_forall_isChartOver (F : MetricFlow.{u} I)
    (hI : I.OrdConnected) (hIn : I.Nontrivial)
    (hcompat : ∀ φ ψ : F.RegularChart, φ.toRegularPartChart.Compatible ψ.toRegularPartChart)
    (hK : ∀ (y : F.regularPart) (A T : ℝ), 0 < A →
      (F.regularPartSpacetime hI hIn hcompat).IsUnscathed y A T 0 →
      ∃ (ψ : F.RegularChart) (p : ψ.Carrier), ψ.IsChartOver hI hIn hcompat p y A T 0)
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
      ((x : F.SpaceTime).time : ℝ) - t₁ ≤ 4 * A * (r / 2) ^ 2 := by
  obtain ⟨T', hT', hunsc'⟩ := hunsc.exists_margin (A' := 3 * r / 4) (by linarith)
  obtain ⟨ψ, p, hψ⟩ := hK x (3 * r / 4) T' (by positivity) hunsc'
  obtain ⟨h₁, hc, hcurv, hA'⟩ :=
    hψ.kernelSpeed_of_lt hr (by linarith) t₁ h₁₂ (by linarith) hRm hA
  exact ⟨ψ, p, h₁, hψ.time_mem, hψ.apply_eq, hc, hcurv, hA'⟩

/-- **The bridge to Lemma 9.19(a) (R-AIR3 AD-2) at the exact unscathed window.** Modulo
`UnscathedChartRealizationK`: let the backward parabolic neighbourhood `P(x; r, -T)` of a regular
point `x` (time `t₂ = t(x)`) be unscathed in `R`, and let `t₁ ≤ t₂` be a time of `I` with
`t₂ - T ≤ t₁` (for `T = t₂ - t₁` this is the hypothesis of journal Proposition 9.19), with
`|Rm| ≤ r⁻²` on `P(x; r, -(t₂ - t₁))` and `t₂ - t₁ ≤ A r²`. Then some regular chart `ψ` has
`t₁, t₂` as chart times and `x = ψ(p, t₂)`, and satisfies the hypotheses of
`RegularChart.exists_wassersteinOnePrimal_dirac_kernel_le_mul_sqrt` with `(r, A) ↦ (r/2, 4A)`.
This is `RegularChart.exists_kernelSpeedChart_of_unscathed` with `t₂ - T < t₁` weakened to
`t₂ - T ≤ t₁`; no condition on times of `I` before `t₁` is needed. -/
theorem RegularChart.exists_kernelSpeedChart_of_unscathed_of_le
    (hK : UnscathedChartRealizationK.{u}) (F : MetricFlow.{u} I) (hI : I.OrdConnected)
    (hIn : I.Nontrivial)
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
  RegularChart.exists_kernelSpeedChart_of_forall_isChartOver F hI hIn hcompat
    (fun y A T hA h => hK F hI hIn hcompat y A T 0 hA h) x hr hunsc t₁ h₁₂ hT hRm hA

end Bamler.MetricFlow

end
