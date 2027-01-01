/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ChangeOfBasepoint
import RicciFlow.Bamler.MetricFlow.Lemma923MapRealizationUnconditional
import RicciFlow.Bamler.MetricFlow.Lemma923MapSlice
import RicciFlow.Bamler.MetricFlow.RegularPartKernelSpeedB
import RicciFlow.Bamler.MetricFlow.SliceBallDimension

/-!
# Lemma 9.23 in dimension `0`: the mass input of Claim 9.23.3

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Section 9.4,
proof of Lemma 9.23 (`Lem_smooth_conv_local`), Claim 9.23.3. The limit maps `φ_{∞,t}` of
Claim 9.23.3 are built from a realization `D` of the flows (`Lemma923Map.Realization`) under the
mass hypothesis `Realization.MassPos` (`Realization.exists_limitMap`). This file proves that
hypothesis outright when the charts of the realization have dimension `0` (lane L4c-2 of scout
S-L4BC), so that in dimension `0` the limit maps exist with no further input.

## Main results

- `Realization.massPos_of_dim_eq_zero`: if every chart of the realization has dimension `0`, then
  `D.MassPos` holds, with mass `m = 1`. `Realization.massPos_of_eventually_dim_eq_zero` only asks
  this for large `k`.
- `Realization.exists_limitMap_of_dim_eq_zero`: the limit maps of Claim 9.23.3 exist for such a
  realization (`Realization.exists_limitMap`).
- `Realization.dim_chart_eq_of_mem_range_toSpaceTime`: the dimension of the chart `φ_k` is pinned
  by the point `x_{idx k}`: it is the dimension of every regular chart through `x_{idx k}`.
- `Realization.massPos_of_exists_regularChart_dim_eq_zero`: the same conclusion as
  `massPos_of_eventually_dim_eq_zero`, from `0`-dimensional regular charts through the points
  `x_{idx k}` instead of the charts of the realization.
- `Realization.exists_limitMap_of_idx_mem_range_dim_eq_zero`: if the points `x_{φ₀ j}` along a
  subsequence `φ₀` lie on `0`-dimensional regular charts (the chart data of dimension `n = 0` of
  `Witness.exists_dim_realization`) and the subsequence of `D` runs inside `φ₀`, the limit maps
  exist. This is what an answer `n = 0` of `Witness.exists_dim_realization` covers: the
  realizations along its subsequence `φ₀`.
- `Witness.exists_dim_realization_massPos`, `Witness.exists_dim_realization_limitMap`: **the
  witness-level form.** In the setting of Section 9.4, for a witness of smooth convergence at
  `x_∞` with `t(x_∞) < sup I^∞`, the realization of `Witness.exists_dim_realization` (in every
  dimension `n`, since IC-71) has, when `n = 0`, the mass input `MassPos` and limit maps.

## Proof

The window `(lo, hi)` is open, so each window time `w` has an earlier window time `w₁ < w`, and
both are chart times. The realization carries the standing assumptions of Section 9.4 along its
subsequence (its field `timewise`, at a window time off the null set `E_∞`): the flows `X^{idx k}`
are `H`-concentrated and almost always intrinsic over left-open intervals. By
`RegularChart.slice_eq_of_dim_eq_zero` (node Z0 of Lemma 9.19(b)) every point of the slice
`X^{idx k}_w` is then the chart point `φ_{k,w}(p)`, so every ball about it is the whole slice and
has conjugate heat measure `1`. Neither positivity of a density nor the constancy of point masses
(`RegularChart.measure_slice_singleton_eq_of_dim_eq_zero`) is used, and no hypothesis beyond the
realization is needed: the standing assumptions `Setting` are not a hypothesis.
-/

open Set Filter MeasureTheory Topology
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Geometry RicciFlow.Geometry.LocalFlowLimitAdapter
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

universe u v w

namespace Bamler.MetricFlow.SmoothConvergence.Lemma923Map.Realization

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ} {H : ℝ≥0}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : ℕ → Type w} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace E (M i)]
  [∀ i, IsManifold 𝓘(ℝ, E) ∞ (M i)] [∀ i, T2Space (M i)]
  {g : ∀ i, ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) (M i)} {y : ∀ i, M i} {s t r R : ℝ}
  {hst : s < t} {L : LocalFlowLimit g y hst r R} {τ : ℕ → ℝ} {xInf : (P none).flow.SpaceTime}
  {xs : ∀ n : ℕ, (P (some n)).flow.SpaceTime}

variable (D : Realization P C J H L τ xInf xs)

/-- **The mass input of Claim 9.23.3 in dimension `0`, for large `k`.** If the charts `φ_k` of the
realization eventually have dimension `0`, then `D.MassPos` holds with `m = 1`: at every window
time `w` the slice `X^{idx k}_w` is the single point `φ_{k,w}(p)`
(`RegularChart.slice_eq_of_dim_eq_zero`, with an earlier window time as the earlier chart time),
so every ball about it has full conjugate heat measure. The standing assumptions used there come
from the realization itself (`timewise`). -/
theorem massPos_of_eventually_dim_eq_zero (hdim : ∀ᶠ k in atTop, (D.chart k).dim = 0) :
    D.MassPos := by
  intro w hw p _ ρ hρ
  obtain ⟨w₀, hw₀, hw₀E⟩ := exists_mem_Ioo_notMem_of_null D.lo_lt_hi D.volume_E
  have hS := D.timewise w₀ ⟨(P none).subset (D.times_none hw₀), hw₀E⟩ id strictMono_id
  refine ⟨1, one_pos, hdim.mono fun k hk => ?_⟩
  obtain ⟨w₁, hw₁lo, hw₁⟩ := exists_between hw.1
  have hw₁mem : w₁ ∈ Ioo D.lo D.hi := ⟨hw₁lo, hw₁.trans hw.2⟩
  have heq : (P (some (D.idx k))).times = I (some (D.idx k)) :=
    (P (some (D.idx k))).subset.antisymm (hS.fullyDefined (some k))
  have hI : (P (some (D.idx k))).times.OrdConnected := by
    rw [heq]
    exact hS.ordConnected (some k)
  have hIl : ∀ t ∈ (P (some (D.idx k))).times, ∃ s ∈ (P (some (D.idx k))).times, s < t := by
    rw [heq]
    exact hS.leftOpen (some k)
  have hball : Metric.ball (D.slice k hw p) ρ = univ := by
    refine eq_univ_of_forall fun z => ?_
    have hz := (D.chart k).slice_eq_of_dim_eq_zero hk hI hIl
      (hS.hConcentrated (some k)) (hS.almostAlwaysIntrinsic k) (D.toCarrier k p)
      (t₁ := ⟨w₁, D.times_some k hw₁mem⟩) (t₂ := ⟨w, D.times_some k hw⟩)
      (D.window_openTimes k (Ioo_subset_Icc_self hw₁mem)).1
      (D.window_openTimes k (Ioo_subset_Icc_self hw)).1 hw₁ z
    rw [← hz]
    exact Metric.mem_ball_self hρ
  rw [hball, measure_univ]

/-- **The mass input of Claim 9.23.3 in dimension `0`** (lane L4c-2). If every chart `φ_k` of the
realization has dimension `0`, then `D.MassPos` holds, with mass `m = 1`: the slices
`X^{idx k}_w` at window times are single points. No hypothesis beyond the realization is needed. -/
theorem massPos_of_dim_eq_zero (hdim : ∀ k, (D.chart k).dim = 0) : D.MassPos :=
  D.massPos_of_eventually_dim_eq_zero (Eventually.of_forall hdim)

/-- **The limit maps of Claim 9.23.3 exist in dimension `0`.** If every chart of the realization
has dimension `0`, there are limit maps `φ_{∞,w}` on a countable dense set of good times along one
diagonal subsequence (`Realization.exists_limitMap` with `massPos_of_dim_eq_zero`). -/
theorem exists_limitMap_of_dim_eq_zero (hdim : ∀ k, (D.chart k).dim = 0) :
    Nonempty (LimitMap D) :=
  D.exists_limitMap (D.massPos_of_dim_eq_zero hdim)

/-- **The points pin the chart dimensions.** The chart `φ_k` of the realization passes through
`x_{idx k}` (field `base`), so its dimension is that of every regular chart `ψ` of `X^{idx k}`
through `x_{idx k}` (`RegularChart.dim_eq_of_toSpaceTime_eq_of_mem`). -/
theorem dim_chart_eq_of_mem_range_toSpaceTime (k : ℕ)
    (ψ : (P (some (D.idx k))).flow.RegularChart) (hψ : xs (D.idx k) ∈ range ψ.toSpaceTime) :
    (D.chart k).dim = ψ.dim := by
  obtain ⟨h, hb⟩ := D.base k
  obtain ⟨⟨b, s⟩, hbs⟩ := hψ
  exact RegularChart.dim_eq_of_toSpaceTime_eq_of_mem (D.chart k) ψ h s.2 (hb.trans hbs.symm)

/-- **The mass input of Claim 9.23.3 when the points are `0`-dimensional.** If, for large `k`,
some regular chart of dimension `0` of `X^{idx k}` passes through `x_{idx k}`, then `D.MassPos`
holds: the charts of the realization then have dimension `0` too
(`dim_chart_eq_of_mem_range_toSpaceTime`). -/
theorem massPos_of_exists_regularChart_dim_eq_zero
    (h0 : ∀ᶠ k in atTop, ∃ ψ : (P (some (D.idx k))).flow.RegularChart, ψ.dim = 0 ∧
      xs (D.idx k) ∈ range ψ.toSpaceTime) :
    D.MassPos :=
  D.massPos_of_eventually_dim_eq_zero
    (h0.mono fun k ⟨ψ, hψ0, hψ⟩ => (D.dim_chart_eq_of_mem_range_toSpaceTime k ψ hψ).trans hψ0)

/-- **The limit maps exist along a `0`-dimensional subsequence.** Let the points `x_{φ₀ j}` along
a subsequence `φ₀` lie on regular charts of dimension `0` (as the chart data of dimension `n = 0`
of `Witness.exists_dim_realization` say), and let the subsequence of the realization eventually
run inside `φ₀`. Then the limit maps of Claim 9.23.3 exist. -/
theorem exists_limitMap_of_idx_mem_range_dim_eq_zero {φ₀ : ℕ → ℕ}
    (h0 : ∀ j, ∃ ψ : (P (some (φ₀ j))).flow.RegularChart, ψ.dim = 0 ∧
      xs (φ₀ j) ∈ range ψ.toSpaceTime)
    (hidx : ∀ᶠ k in atTop, D.idx k ∈ range φ₀) :
    Nonempty (LimitMap D) :=
  D.exists_limitMap (D.massPos_of_exists_regularChart_dim_eq_zero
    (hidx.mono fun _ ⟨j, hj⟩ => hj ▸ h0 j))

end Bamler.MetricFlow.SmoothConvergence.Lemma923Map.Realization

namespace Bamler.MetricFlow.SmoothConvergence

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ} {H : ℝ≥0}
  {hI : ∀ o, (P o).times.OrdConnected} {hIn : ∀ o, (P o).times.Nontrivial}
  {hcompat : RegularPartsCompatible P} {xInf : (P none).flow.SpaceTime}

/-- **The realization of Lemma 9.23 with its mass input in dimension `0`.** In the setting of
Section 9.4, let the convergence be smooth at `x_∞` (witness `w`) with `t(x_∞) < sup I^∞`. Then
for some dimension `n` there are chart data of dimension `n` and a realization `D` whose charts
have dimension `n` (`Witness.exists_dim_realization`), and if `n = 0` then `D.MassPos` holds
(`Realization.massPos_of_dim_eq_zero`). The chart data pin `n` along their subsequence `φ₀`, and
`D` runs along a further subsequence of `φ₀`. -/
theorem Witness.exists_dim_realization_massPos (hS : Setting P C J H)
    (w : Witness C J hI hIn hcompat xInf) (hlt : ∃ s ∈ I none, (xInf.time : ℝ) < s) :
    ∃ n : ℕ, (∃ (r α : ℝ), 0 < r ∧ 0 < α ∧ ∃ φ₀ : ℕ → ℕ, StrictMono φ₀ ∧ ∀ k,
      ∃ (ψ : (P (some (φ₀ k))).flow.RegularChart) (hn : ψ.dim = n) (yk : ψ.Carrier)
        (ht : ((w.point (φ₀ k)).time : ℝ) ∈ ψ.times),
        ψ.toSpaceTime (yk, ⟨_, ht⟩) = w.point (φ₀ k) ∧
          ((ψ.toChartFlow yk (w.point (φ₀ k)).time).castDim hn).Bounds r α ∧
          Icc (((w.point (φ₀ k)).time : ℝ) - r ^ 2) ((w.point (φ₀ k)).time + r ^ 2) ⊆
            ψ.openTimes) ∧
      ∃ (r : ℝ) (hr : 0 < r) (c : ℕ → ChartFlow.{u} n) (τ : ℕ → ℝ)
        (L : ChartFlowLimit c hr (terminalRadius n r / 8) (3 * terminalRadius n r / 2))
        (D : Lemma923Map.Realization P C J H L τ xInf w.point),
        (∀ k, (D.chart k).dim = n) ∧ (n = 0 → D.MassPos) := by
  obtain ⟨n, hch, r, hr, c, τ, L, D, hD⟩ := w.exists_dim_realization hS hlt
  exact ⟨n, hch, r, hr, c, τ, L, D, hD, fun hn =>
    D.massPos_of_dim_eq_zero fun k => (hD k).trans hn⟩

/-- **The realization of Lemma 9.23 with its limit maps in dimension `0`.** With the hypotheses and
the data of `Witness.exists_dim_realization_massPos`, if `n = 0` the limit maps of Claim 9.23.3
exist (`Realization.exists_limitMap_of_dim_eq_zero`). -/
theorem Witness.exists_dim_realization_limitMap (hS : Setting P C J H)
    (w : Witness C J hI hIn hcompat xInf) (hlt : ∃ s ∈ I none, (xInf.time : ℝ) < s) :
    ∃ n : ℕ, (∃ (r α : ℝ), 0 < r ∧ 0 < α ∧ ∃ φ₀ : ℕ → ℕ, StrictMono φ₀ ∧ ∀ k,
      ∃ (ψ : (P (some (φ₀ k))).flow.RegularChart) (hn : ψ.dim = n) (yk : ψ.Carrier)
        (ht : ((w.point (φ₀ k)).time : ℝ) ∈ ψ.times),
        ψ.toSpaceTime (yk, ⟨_, ht⟩) = w.point (φ₀ k) ∧
          ((ψ.toChartFlow yk (w.point (φ₀ k)).time).castDim hn).Bounds r α ∧
          Icc (((w.point (φ₀ k)).time : ℝ) - r ^ 2) ((w.point (φ₀ k)).time + r ^ 2) ⊆
            ψ.openTimes) ∧
      ∃ (r : ℝ) (hr : 0 < r) (c : ℕ → ChartFlow.{u} n) (τ : ℕ → ℝ)
        (L : ChartFlowLimit c hr (terminalRadius n r / 8) (3 * terminalRadius n r / 2))
        (D : Lemma923Map.Realization P C J H L τ xInf w.point),
        (∀ k, (D.chart k).dim = n) ∧ (n = 0 → Nonempty (Lemma923Map.LimitMap D)) := by
  obtain ⟨n, hch, r, hr, c, τ, L, D, hD⟩ := w.exists_dim_realization hS hlt
  exact ⟨n, hch, r, hr, c, τ, L, D, hD, fun hn =>
    D.exists_limitMap_of_dim_eq_zero fun k => (hD k).trans hn⟩

end Bamler.MetricFlow.SmoothConvergence

end
