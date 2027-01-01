/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.Lemma923MapRealizationConstruct
import RicciFlow.Bamler.MetricFlow.ChartRealizationFlows
import RicciFlow.Bamler.MetricFlow.ChartRealizationProof

/-!
# The realization of Lemma 9.23, unconditionally

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Section 9.4,
Lemma 9.23 (the setting before Claim 9.23.3). Lane Q1 (S-HKC L5).

The constructor `Witness.exists_dim_realization_of_exists_chartFlows_window`
(`Lemma923MapRealizationConstruct`) takes the chart window as a hypothesis. The chart window is
`Witness.exists_chartFlows_window` (IC-62), which is conditional on `UnscathedChartRealizationK`.
That named hypothesis is now the theorem `unscathedChartRealizationK` (IC-64, accepted by R-FB9), so
the realization exists with no hypothesis beyond the setting.

## Main results

- `Witness.exists_dim_realization`: in the setting of Section 9.4, for a witness `w` of smooth
  convergence at `x_∞` with `t(x_∞) < sup I^∞`, there are a dimension `n` and chart data of
  dimension `n` and a `Lemma923Map.Realization` whose charts have dimension `n` (every `n`,
  including `n = 0`, through IC-69's `exists_localFlowLimit_of_chartFlows_all`).
- `Witness.exists_dim_chartRealization`: the same with the chart bounds, the chart windows and
  a chart realization of the chart data (`Realization.IsChartRealization`).
-/

open Set Filter MeasureTheory Topology
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Geometry RicciFlow.Geometry.LocalFlowLimitAdapter
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

universe u v

namespace Bamler.MetricFlow.SmoothConvergence

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ} {H : ℝ≥0}
  {hI : ∀ o, (P o).times.OrdConnected} {hIn : ∀ o, (P o).times.Nontrivial}
  {hcompat : RegularPartsCompatible P} {xInf : (P none).flow.SpaceTime}

/-- **The realization of Lemma 9.23 exists** (no hypothesis beyond the setting). In the setting of
Section 9.4, let the convergence be smooth at `x_∞` (witness `w`) with `t(x_∞) < sup I^∞`. Then for
some dimension `n` there are chart data of dimension `n` (the chart window of
`Witness.exists_chartFlows_window`) and a local flow limit `L` of the chart flows,
shifted by base times `τ`, realized in the flows by a realization `D` whose charts have dimension
`n`. -/
theorem Witness.exists_dim_realization (hS : Setting P C J H)
    (w : Witness C J hI hIn hcompat xInf) (hlt : ∃ s ∈ I none, (xInf.time : ℝ) < s) :
    ∃ n : ℕ, (∃ (r α : ℝ), 0 < r ∧ 0 < α ∧ ∃ φ₀ : ℕ → ℕ, StrictMono φ₀ ∧ ∀ k,
      ∃ (ψ : (P (some (φ₀ k))).flow.RegularChart) (hn : ψ.dim = n) (yk : ψ.Carrier)
        (ht : ((w.point (φ₀ k)).time : ℝ) ∈ ψ.times),
        ψ.toSpaceTime (yk, ⟨_, ht⟩) = w.point (φ₀ k) ∧
          ((ψ.toChartFlow yk (w.point (φ₀ k)).time).castDim hn).Bounds r α ∧
          Icc (((w.point (φ₀ k)).time : ℝ) - r ^ 2) ((w.point (φ₀ k)).time + r ^ 2) ⊆
            ψ.openTimes) ∧
      (∃ (r : ℝ) (hr : 0 < r) (c : ℕ → ChartFlow.{u} n) (τ : ℕ → ℝ)
        (L : ChartFlowLimit c hr (terminalRadius n r / 8) (3 * terminalRadius n r / 2))
        (D : Lemma923Map.Realization P C J H L τ xInf w.point), ∀ k, (D.chart k).dim = n) :=
  w.exists_dim_realization_of_exists_chartFlows_window hS hlt
    (w.exists_chartFlows_window_unconditional hS hlt)

/-- **The chart realization of Lemma 9.23 exists** (no hypothesis beyond the setting; R-AIR11 A3,
statement from the review's consumer): in the setting of Section 9.4, for a witness `w` of smooth
convergence at `x_∞` with `t(x_∞) < sup I^∞`, there are a dimension `n`, chart data
`(φ₀, ψ, yk)` of dimension `n` with the chart bounds and the chart windows, and a local flow limit
`L` of their chart flows realized by a chart realization `D` of the chart data
(`Realization.IsChartRealization`). The form with the mass input `MassPos` is
`Witness.exists_chartRealization_massPos` (`Lemma923MapMass`). -/
theorem Witness.exists_dim_chartRealization (hS : Setting P C J H)
    (w : Witness C J hI hIn hcompat xInf) (hlt : ∃ s ∈ I none, (xInf.time : ℝ) < s) :
    ∃ (n : ℕ) (r α : ℝ) (hr : 0 < r), 0 < α ∧ ∃ φ₀ : ℕ → ℕ, StrictMono φ₀ ∧
      ∃ (ψ : ∀ k, (P (some (φ₀ k))).flow.RegularChart) (hn : ∀ k, (ψ k).dim = n)
        (yk : ∀ k, (ψ k).Carrier),
        (∀ k, (((ψ k).toChartFlow (yk k) (w.point (φ₀ k)).time).castDim (hn k)).Bounds r α) ∧
        (∀ k, Icc (((w.point (φ₀ k)).time : ℝ) - r ^ 2) ((w.point (φ₀ k)).time + r ^ 2) ⊆
          (ψ k).openTimes) ∧
        ∃ (L : ChartFlowLimit
            (fun k => ((ψ k).toChartFlow (yk k) (w.point (φ₀ k)).time).castDim (hn k))
            hr (terminalRadius n r / 8) (3 * terminalRadius n r / 2))
          (D : Lemma923Map.Realization P C J H L (fun k => ((w.point (φ₀ k)).time : ℝ)) xInf
            w.point),
          D.IsChartRealization ψ hn yk :=
  w.exists_dim_chartRealization_of_exists_chartFlows_window hS hlt
    (w.exists_chartFlows_window_unconditional hS hlt)

end Bamler.MetricFlow.SmoothConvergence

end
