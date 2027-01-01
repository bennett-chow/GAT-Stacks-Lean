/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.RegularPartIntrinsicBall
import RicciFlow.Bamler.MetricFlow.ChartRealizationProofPaper

/-! # Chart-independent worldline uniqueness over closed chart intervals

Bamler II, Claim 9.12.1 (uniqueness of the integral curves of `∂_𝔱`), in the form used by the
window flow-out arguments of Bamler III `Lem_improve_rrm_10`. The kernel lemma
`RegularChart.toSpaceTime_eq_of_transitionsTimeIndependent` (`RegularPartIntrinsicBall.lean`)
needs the common interval inside the relative interiors `openTimes` of both chart intervals.
Charts in the flow-out arguments are given over closed intervals `uIcc t s`, whose endpoints need
not be relatively open; at a regular point they are
(`RegularChart.mem_openTimes_of_isRegularPoint`).

* `regularChart_Ioo_subset_openTimes`, `regularChart_Icc_subset_openTimes`: interior chart times
  are relatively open, and a closed chart interval with relatively open endpoints lies in
  `openTimes`.
* `regularChart_mem_openTimes_of_eq`: a time at which a chart point equals a point of another
  chart at a relatively open time of that chart is relatively open for the first chart.
* `regularChart_worldline_eq_of_eq`: in a flow with time-independent transitions, two regular
  charts over a closed interval `[a, b]` with relatively open endpoints, whose worldlines meet at
  one time of `[a, b]`, agree at every time of `[a, b]`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open Bamler Bamler.MetricFlow
universe u
namespace RicciFlow.Bamler.Structure

variable {I : Set ℝ} {F : MetricFlow.{u} I}

/-- An open time interval inside a chart interval consists of relatively open chart times. -/
theorem regularChart_Ioo_subset_openTimes (χ : F.RegularChart) {a b : ℝ}
    (hsub : Ioo a b ⊆ χ.times) : Ioo a b ⊆ χ.openTimes := fun _ ht =>
  ⟨hsub ht, mem_nhdsWithin_of_mem_nhds (Filter.mem_of_superset (Ioo_mem_nhds ht.1 ht.2) hsub)⟩

/-- A closed chart interval whose endpoints are relatively open chart times lies in the relative
interior of the chart interval. -/
theorem regularChart_Icc_subset_openTimes (χ : F.RegularChart) {a b : ℝ}
    (hsub : Icc a b ⊆ χ.times) (ha : a ∈ χ.openTimes) (hb : b ∈ χ.openTimes) :
    Icc a b ⊆ χ.openTimes := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with h1 | h1
  · rw [← h1]
    exact ha
  rcases eq_or_lt_of_le ht.2 with h2 | h2
  · rw [h2]
    exact hb
  exact regularChart_Ioo_subset_openTimes χ (Ioo_subset_Icc_self.trans hsub) ⟨h1, h2⟩

/-- **Relatively open times transfer along an equality of chart points.** If `φ(p, s) = ψ(q, s)`
and `s` is a relatively open time of `ψ`, then `s` is a relatively open time of `φ`: the common
point is regular. -/
theorem regularChart_mem_openTimes_of_eq (φ ψ : F.RegularChart) {s : ℝ} (hφ : s ∈ φ.times)
    (hψ : s ∈ ψ.openTimes) {p : φ.Carrier} {q : ψ.Carrier}
    (h : φ.toSpaceTime (p, ⟨s, hφ⟩) = ψ.toSpaceTime (q, ⟨s, hψ.1⟩)) : s ∈ φ.openTimes :=
  RegularChart.mem_openTimes_of_isRegularPoint φ (p, ⟨s, hφ⟩)
    (h ▸ ψ.isRegularPoint (q, ⟨s, hψ.1⟩) hψ.2)

/-- **Chart-independent worldline uniqueness** (Bamler II Claim 9.12.1). In a flow with
time-independent slice transitions, let `[a, b]` lie in the intervals of two regular charts `φ`,
`ψ`, with `a`, `b` relatively open times of both. If the worldlines `s ↦ φ(p, s)` and
`s ↦ ψ(q, s)` meet at one time `s₀ ∈ [a, b]`, they agree at every time `s₁ ∈ [a, b]`. -/
theorem regularChart_worldline_eq_of_eq (hTI : F.TransitionsTimeIndependent)
    (φ ψ : F.RegularChart) {a b : ℝ} (hφ : Icc a b ⊆ φ.times) (hψ : Icc a b ⊆ ψ.times)
    (hφa : a ∈ φ.openTimes) (hφb : b ∈ φ.openTimes) (hψa : a ∈ ψ.openTimes)
    (hψb : b ∈ ψ.openTimes) {p : φ.Carrier} {q : ψ.Carrier} {s₀ s₁ : ℝ}
    (hs₀ : s₀ ∈ Icc a b) (hs₁ : s₁ ∈ Icc a b)
    (h : φ.toSpaceTime (p, ⟨s₀, hφ hs₀⟩) = ψ.toSpaceTime (q, ⟨s₀, hψ hs₀⟩)) :
    φ.toSpaceTime (p, ⟨s₁, hφ hs₁⟩) = ψ.toSpaceTime (q, ⟨s₁, hψ hs₁⟩) :=
  RegularChart.toSpaceTime_eq_of_transitionsTimeIndependent hTI φ ψ
    (regularChart_Icc_subset_openTimes φ hφ hφa hφb)
    (regularChart_Icc_subset_openTimes ψ hψ hψa hψb) hs₀ hs₁ h

end RicciFlow.Bamler.Structure
