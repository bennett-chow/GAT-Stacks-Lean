/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ChartRealization

/-!
# Chart realization along a subsequence, keeping the chart window

Companion of `RicciFlow.Bamler.MetricFlow.ChartRealization`, for the chart at the start of the
proof of journal Lemma 9.23. `ChartRealizationK` gives charts of one dimension `n` with the bounds
of Definition 9.20 at infinitely many `k`, and forgets the time window of the chart over
`P(x_k; r)`. The proof of the reduction
`SmoothConvergence.chartRealizationK_of_unscathedChartRealization` knows more:
`SmoothConvergence.Witness.eventually_exists_chart_bounds_window` keeps the window
`[t(x_k) - ρ², t(x_k) + ρ²]` in the relative interior of the chart interval. This file passes it
to a strictly increasing subsequence.

## Main results

- `SmoothConvergence.Witness.exists_chartFlows_window` (stated with the hypothesis
  `UnscathedChartRealizationK`): in the setting of Section 9.4, for a witness of smooth convergence
  at `x_∞` with `t(x_∞) < sup I^∞`, there are a dimension `n`, `r, α > 0` and a strictly increasing
  `φ₀` such that every `x_{φ₀ k}` carries a regular chart `ψ` of dimension `n` whose chart flow
  satisfies the bounds of Definition 9.20 at `(r, α)` and whose chart interval has
  `[t(x_{φ₀ k}) - r², t(x_{φ₀ k}) + r²]` in its relative interior `ψ.openTimes`.

The hypothesis `UnscathedChartRealizationK` is the theorem `unscathedChartRealizationK`
(`ChartRealizationProof`, IC-64). The hypothesis-free forms of this statement and of
`Witness.eventually_exists_chart_bounds_window` are
`SmoothConvergence.Witness.exists_chartFlows_window_unconditional` and
`SmoothConvergence.Witness.eventually_exists_chart_bounds_window_unconditional`
(`ChartRealizationProofConsumers`).
-/

open Set Filter
open scoped NNReal

noncomputable section

namespace Bamler.MetricFlow.SmoothConvergence

universe u v

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ}
  {hI : ∀ o, (P o).times.OrdConnected} {hIn : ∀ o, (P o).times.Nontrivial}
  {hcompat : RegularPartsCompatible P} {xInf : (P none).flow.SpaceTime}

/-- **Chart realization along a subsequence, keeping the chart window** (modulo
`UnscathedChartRealizationK`; the chart at the start of the proof of journal Lemma 9.23). In the
setting of Section 9.4, let `w` be a witness of smooth convergence at `x_∞` with
`t(x_∞) < sup I^∞`. Then there are a dimension `n`, `r, α > 0` and a strictly increasing `φ₀`
such that every `x_{φ₀ k}` is `ψ(y_k, t(x_{φ₀ k}))` for a regular chart `ψ` of `X^{φ₀ k}` of
dimension `n`, whose chart flow at `(y_k, t(x_{φ₀ k}))` satisfies the bounds of Definition 9.20
at `(r, α)`, and whose chart interval has `[t(x_{φ₀ k}) - r², t(x_{φ₀ k}) + r²]` in its relative
interior. From `Witness.eventually_exists_chart_bounds_window`: one dimension `n ≤ ⌊H/4⌋` occurs
infinitely often (finite pigeonhole), and those `k` are the values of a strictly increasing `φ₀`
(`Filter.extraction_of_frequently_atTop`). -/
theorem Witness.exists_chartFlows_window (hK : UnscathedChartRealizationK.{u}) {H : ℝ≥0}
    (hS : Setting P C J H) (w : Witness C J hI hIn hcompat xInf)
    (hlt : ∃ s ∈ I none, (xInf.time : ℝ) < s) :
    ∃ (n : ℕ) (r α : ℝ), 0 < r ∧ 0 < α ∧ ∃ φ₀ : ℕ → ℕ, StrictMono φ₀ ∧ ∀ k,
      ∃ (ψ : (P (some (φ₀ k))).flow.RegularChart) (hn : ψ.dim = n) (yk : ψ.Carrier)
        (ht : ((w.point (φ₀ k)).time : ℝ) ∈ ψ.times),
        ψ.toSpaceTime (yk, ⟨_, ht⟩) = w.point (φ₀ k) ∧
          ((ψ.toChartFlow yk (w.point (φ₀ k)).time).castDim hn).Bounds r α ∧
          Icc (((w.point (φ₀ k)).time : ℝ) - r ^ 2) ((w.point (φ₀ k)).time + r ^ 2) ⊆
            ψ.openTimes := by
  obtain ⟨ρ, β, hρ, hβ, hev⟩ := w.eventually_exists_chart_bounds_window hK hS hlt
  obtain ⟨d, -, hfreq⟩ := exists_mem_frequently_of_eventually_exists_mem _ hev
  obtain ⟨φ₀, hφ₀, h⟩ := extraction_of_frequently_atTop hfreq
  exact ⟨d, ρ, ChartRealization.ballVolumeConstant d w.scale β (ρ / 2), hρ,
    ChartRealization.ballVolumeConstant_pos d w.scale_pos hβ (half_pos hρ), φ₀, hφ₀, h⟩

end Bamler.MetricFlow.SmoothConvergence

end
