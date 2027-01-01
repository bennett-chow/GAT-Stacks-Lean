/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ChartRealizationFlows

/-!
# Consumers of the chart realization with its window

Companion of `RicciFlow.Bamler.MetricFlow.ChartRealizationFlows`. Two abstract consumers of
`SmoothConvergence.Witness.exists_chartFlows_window`, modulo `UnscathedChartRealizationK`:

- it gives back `ChartRealizationK` (a strictly increasing subsequence is cofinal, so a property
  of every `x_{φ₀ k}` holds at infinitely many `k`);
- for every `k`, the base time `t(x_{φ₀ k})` lies in the relative interior of the chart interval,
  and so does every time within `r²` of it.
-/

open Set Filter Topology
open scoped NNReal

noncomputable section

namespace Bamler.MetricFlow.SmoothConvergence

universe u v

/-- **The windowed realization gives back `ChartRealizationK`**: the charts along the strictly
increasing `φ₀` occur at infinitely many `k` (`StrictMono.tendsto_atTop`), and the window is
dropped. -/
example (hK : UnscathedChartRealizationK.{u}) : ChartRealizationK.{u, v} := by
  intro I P A C J H hS hI hIn hcompat xInf w hlt
  obtain ⟨n, r, α, hr, hα, φ₀, hφ₀, h⟩ := w.exists_chartFlows_window hK hS hlt
  refine ⟨n, r, α, hr, hα, hφ₀.tendsto_atTop.frequently (Frequently.of_forall fun k => ?_)⟩
  obtain ⟨ψ, hn, y, ht, happ, hb, -⟩ := h k
  exact ⟨ψ, hn, y, ht, happ, hb⟩

/-- **The base times lie in the open chart windows**: along the subsequence, every time within
`r²` of `t(x_{φ₀ k})`, and `t(x_{φ₀ k})` itself, is a time of the relative interior of the chart
interval, so the chart interval is a neighbourhood of it in the time domain of `X^{φ₀ k}`. -/
example {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
    {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ} {H : ℝ≥0}
    {hI : ∀ o, (P o).times.OrdConnected} {hIn : ∀ o, (P o).times.Nontrivial}
    {hcompat : RegularPartsCompatible P} {xInf : (P none).flow.SpaceTime}
    (hK : UnscathedChartRealizationK.{u}) (hS : Setting P C J H)
    (w : Witness C J hI hIn hcompat xInf) (hlt : ∃ s ∈ I none, (xInf.time : ℝ) < s) :
    ∃ r : ℝ, 0 < r ∧ ∃ φ₀ : ℕ → ℕ, StrictMono φ₀ ∧ ∀ k,
      ∃ ψ : (P (some (φ₀ k))).flow.RegularChart,
        ((w.point (φ₀ k)).time : ℝ) ∈ ψ.openTimes ∧
          ψ.times ∈ 𝓝[(P (some (φ₀ k))).times] ((w.point (φ₀ k)).time : ℝ) := by
  obtain ⟨_, r, _, hr, _, φ₀, hφ₀, h⟩ := w.exists_chartFlows_window hK hS hlt
  refine ⟨r, hr, φ₀, hφ₀, fun k => ?_⟩
  obtain ⟨ψ, _, _, _, _, _, hwin⟩ := h k
  have hmem : ((w.point (φ₀ k)).time : ℝ) ∈ ψ.openTimes :=
    hwin ⟨by linarith [sq_nonneg r], by linarith [sq_nonneg r]⟩
  exact ⟨ψ, hmem, hmem.2⟩

end Bamler.MetricFlow.SmoothConvergence

end
