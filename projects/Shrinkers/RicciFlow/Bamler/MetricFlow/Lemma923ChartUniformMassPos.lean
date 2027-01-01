/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.Lemma923ChartUniformMass
import RicciFlow.Bamler.MetricFlow.Lemma923ChartUniformCentre
import RicciFlow.Bamler.MetricFlow.Lemma923MapMass
import RicciFlow.Bamler.MetricFlow.ConvergenceChartSubseq

/-!
# UC4: the chart realization with `MassPos`, uniformly in the subsequence

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Section 9.4,
Lemma 9.23 (`Lem_smooth_conv_local`, arXiv v2 `synthflow31-arxiv-2.tex`, l.5465–5476) and
Claim 9.23.2 (`Cl_inf_vp_positive`, l.5540–5592). The paper's chart clause holds on the
parabolic neighbourhood `P(x_∞; r_*(α))` of a radius `r_*(α)` that depends only on the scale of
Definition 9.20 and on the density bound `α`, along every subsequence. This file is UC4 of the
L7-W plan (the project notes §1–2, checkpoint UC-D), towards the uniform chart clause
`UniformChartAt`: the chart realization with the mass input `MassPos` of
`Witness.exists_pointed_chartRealization_massPos`, along EVERY subsequence `σ`, with a shape
(`Realization.UniformShape`) whose parameters are fixed before `σ`.

## The construction

Before `σ`: the chart scale `r` and the volume constant `α` of Definition 9.20
(`Witness.exists_uniform_chartFlows_window`, the minimum of the volume constants of the finitely
many dimensions `d ≤ ⌊H/4⌋`); times `s₀ < t(x_∞) < s'` of `I^∞` and the window margin
`δ_w = windowMargin s₀ t(x_∞) s' (r²/3)`; the radius `ρ = min_d forwardMassRadius d r` and the
mass `m₃` of `X^∞` at the radius `ρ/4`
(`MetricFlowPair.exists_measure_ball_ge_of_isHCenter`), a real `0 < m` with `m < m₃`; the forward
time `Δ = min (δ_w/2) (min_d forwardMassTime H (uniformStageBallRadius d r) ρ m)`. The dimension
`n` of the charts varies with `σ` but takes only the values `d ≤ ⌊H/4⌋` (Proposition 9.18), so
every constant is a minimum (or maximum) over these `d` (risk R7 of the plan):
- `δu = Δ`, `ρu = min_d uniformLimitBallRadius d r`, `A' = max_d 4 (r²/3)/uniformRoomRadius d r²`.

Along `σ`: the chart data of the dimension pigeonhole; UC-B's realization `D`
(`Lemma923Map.exists_chartRealization_of_chartFlows_uniformShape`), whose window contains
`[t(x_∞) - δ_w, t(x_∞) + δ_w]`. For `n = 0`, `D` itself has `MassPos`
(`Realization.massPos_of_dim_eq_zero`). For `n ≠ 0`, IC-45's density limit `v` along `φ`
(`LocalFlowLimit.exists_density_smooth_limit`), UC3 with the strong maximum principle
(`Realization.density_limit_pos_forward`: `v > 0` on `((s + t)/2, Δ] × C(c)`, `C(c)` the connected
component of the centre) and the explicit CP-M.4 (`Realization.massPos_shrink_restrict`, with
`O = C(c)`, `a = -r²/6`, `b = Δ`) give the realization `D'` shrunk to the window
`(max lo (t(x_∞) - r²/6), min hi (t(x_∞) + Δ))` and to `M'' = C(c) ∩ M'`, restricted along `φ`.
Its shape is re-derived from UC6 (`Realization.isCompact_closedBall_limitMetric_subset_space`
applied to `D'`): the base ball of radius `uniformSpaceRadius n r` lies in `C(c)` (Riemannian
balls are path-connected, `isPathConnected_riemannianBallOf`) and in `M'`.

## Main results

- `Witness.exists_uniform_chartFlows_window`: the chart scale `r` and one volume constant `α` do
  not depend on the subsequence; along every `σ` there are chart data of dimension `n ≤ ⌊H/4⌋`.
- `Witness.exists_uniform_chartRealization_massPos` (**UC4**): in the setting of Section 9.4, for
  a witness of smooth convergence at `x_∞` with `t(x_∞) < sup I^∞`, there are `r, α, δu, ρu,
  A' > 0` such that along every subsequence `σ` there are chart data along `σ ∘ φ₀` (bounds `hb`
  at `(r, α)`, windows `hwk`, chart points), a local flow limit `L` and a chart realization `D` of
  the `σ`-reindexed data with `MassPos` and `UniformShape δu ρu A'`.
- `Witness.exists_uniform_chartRealization_massPos_dim_le`: UC4 with the dimension bound
  `n ≤ ⌊H/4⌋` (Proposition 9.18, through the pigeonhole of
  `Witness.exists_uniform_chartFlows_window`), so that consumers can fix constants for the
  finitely many dimensions before `σ`; UC4 is its corollary.

## Labels

UC4 is **P**: unconditional given the setting, like `Witness.exists_chartRealization_massPos`.
Its `MassPos` is strictly stronger than the paper's density input `liminf vⁱ(xᵢ) ≥ α` of the
radius `r_*(α)` (R-AIR7 F2); that density bound is not used, nor is Lemma 9.15(a) (the time
extent comes from UC3). (The `α` exported here is the volume constant of Definition 9.20, not the
paper's density bound.) The radius `r_*(α)` of the paper is replaced by the `σ`-independent
shape `(δu, ρu, A')`. No K.
-/

open Set Filter MeasureTheory Topology
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Geometry RicciFlow.Geometry.LocalFlowLimitAdapter
open RicciFlow.Analysis.Heat.SmoothKernel (borelOf)
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

universe u v w

namespace Bamler.MetricFlow.SmoothConvergence

open ChartFlow Lemma923Map

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ} {H : ℝ≥0}
  {hI : ∀ o, (P o).times.OrdConnected} {hIn : ∀ o, (P o).times.Nontrivial}
  {hcompat : RegularPartsCompatible P} {xInf : (P none).flow.SpaceTime}

/-- **The chart scale and the volume constant do not depend on the subsequence** (L7-W, from the
probe). From the ORIGINAL witness, `Witness.eventually_exists_chart_bounds_window_unconditional`
gives `ρ, β` with chart bounds for ALL large `k`, at the volume constant
`ballVolumeConstant d w.scale β (ρ/2)` of the chart dimension `d ≤ ⌊H/4⌋`. So `r = ρ` and
`α = min_d ballVolumeConstant d w.scale β (ρ/2)` are fixed before the subsequence; along every
`σ` the dimension pigeonhole (`exists_mem_frequently_of_eventually_exists_mem`) picks `n ≤ ⌊H/4⌋`
and `φ₀`, and the chart flows along `σ ∘ φ₀` satisfy the bounds of Definition 9.20 at `(r, α)`. -/
theorem Witness.exists_uniform_chartFlows_window (hS : Setting P C J H)
    (w : Witness C J hI hIn hcompat xInf) (hlt : ∃ s ∈ I none, (xInf.time : ℝ) < s) :
    ∃ r α : ℝ, 0 < r ∧ 0 < α ∧ ∀ σ : ℕ → ℕ, StrictMono σ →
      ∃ n ∈ Finset.range (⌊(H : ℝ) / 4⌋₊ + 1), ∃ φ₀ : ℕ → ℕ, StrictMono φ₀ ∧ ∀ k,
        ∃ (ψ : (P (some (σ (φ₀ k)))).flow.RegularChart) (hn : ψ.dim = n) (yk : ψ.Carrier)
          (ht : ((w.point (σ (φ₀ k))).time : ℝ) ∈ ψ.times),
          ψ.toSpaceTime (yk, ⟨_, ht⟩) = w.point (σ (φ₀ k)) ∧
            ((ψ.toChartFlow yk (w.point (σ (φ₀ k))).time).castDim hn).Bounds r α ∧
            Icc (((w.point (σ (φ₀ k))).time : ℝ) - r ^ 2) ((w.point (σ (φ₀ k))).time + r ^ 2) ⊆
              ψ.openTimes := by
  obtain ⟨ρ, β, hρ, hβ, hev⟩ := w.eventually_exists_chart_bounds_window_unconditional hS hlt
  have hne : (Finset.range (⌊(H : ℝ) / 4⌋₊ + 1)).Nonempty :=
    ⟨0, Finset.mem_range.2 (Nat.succ_pos _)⟩
  refine ⟨ρ, (Finset.range (⌊(H : ℝ) / 4⌋₊ + 1)).inf' hne
      fun d => ChartRealization.ballVolumeConstant d w.scale β (ρ / 2), hρ,
    (Finset.lt_inf'_iff hne).2 fun d _ =>
      ChartRealization.ballVolumeConstant_pos d w.scale_pos hβ (half_pos hρ), fun σ hσ => ?_⟩
  obtain ⟨d, hd, hfreq⟩ :=
    exists_mem_frequently_of_eventually_exists_mem _ (hσ.tendsto_atTop.eventually hev)
  obtain ⟨φ₀, hφ₀, h⟩ := extraction_of_frequently_atTop hfreq
  refine ⟨d, hd, φ₀, hφ₀, fun k => ?_⟩
  obtain ⟨ψ, hn, yk, ht, happ, hb, hwk⟩ := h k
  exact ⟨ψ, hn, yk, ht, happ, ⟨hb.isRicciFlowOn, hb.isCompact_closure, hb.curvature,
    (ENNReal.ofReal_le_ofReal (Finset.inf'_le _ hd)).trans hb.volume⟩, hwk⟩

attribute [local instance] borelOf
attribute [-instance] Subtype.instMeasurableSpace

/-- **UC4 with the dimension bound: the chart realization with `MassPos`, uniformly in the
subsequence** (status P; the `σ`-uniform form of
`Witness.exists_pointed_chartRealization_massPos`). In the setting of
Section 9.4, let the convergence be smooth at `x_∞` (witness `w`) with `t(x_∞) < sup I^∞`. Then
there are `r, α, δu, ρu, A' > 0` such that along EVERY subsequence `σ` there are a dimension `n`,
a subsequence `φ₀`, regular charts `ψ k` of `X^{σ (φ₀ k)}` of dimension `n` with chart points
`yk k`, whose chart flows satisfy the bounds of Definition 9.20 at `(r, α)` (`hb`), whose time
intervals are neighbourhoods of `[t(x_{σ (φ₀ k)}) - r², t(x_{σ (φ₀ k)}) + r²]` (`hwk`) and with
`ψ k (yk k, t(x_{σ (φ₀ k)})) = x_{σ (φ₀ k)}` (`happ`), a local flow limit `L` of the chart flows
(UC0's capture and ball radii) and a realization `D` of `L` for the data reindexed along `σ`
which is the chart realization of the chart data, satisfies `MassPos`, and has the uniform shape
`(δu, ρu, A')`: its window contains `[t(x_∞) - δu, t(x_∞) + δu]`, `4 (hi - lo)/ρ₀² ≤ A'`,
`ρu ≤ ρ₀`, and at every window time the closed `g'_w`-ball of radius `ρu` about the centre is
compact and lies in `M'`. The parameters `r, α, δu, ρu, A'` depend only on the witness, on `H`
and on `X^∞`; only `n` and the chart data depend on `σ`, and `n ≤ ⌊H/4⌋` (Proposition 9.18,
through the pigeonhole of `Witness.exists_uniform_chartFlows_window`). The bound comes right
after `n`, so that consumers fixing constants for the dimensions `d ≤ ⌊H/4⌋` before `σ` can use
it at once; `Witness.exists_uniform_chartRealization_massPos` forgets it. -/
theorem Witness.exists_uniform_chartRealization_massPos_dim_le (hS : Setting P C J H)
    (w : Witness C J hI hIn hcompat xInf) (hlt : ∃ s ∈ I none, (xInf.time : ℝ) < s) :
    ∃ (r : ℝ) (hr : 0 < r) (α δu ρu A' : ℝ), 0 < α ∧ 0 < δu ∧ 0 < ρu ∧ 0 < A' ∧
      ∀ σ : ℕ → ℕ, StrictMono σ →
      ∃ n : ℕ, n ≤ ⌊(H : ℝ) / 4⌋₊ ∧ ∃ φ₀ : ℕ → ℕ, StrictMono φ₀ ∧
        ∃ (ψ : ∀ k, (P (some (σ (φ₀ k)))).flow.RegularChart) (hn : ∀ k, (ψ k).dim = n)
          (yk : ∀ k, (ψ k).Carrier),
          (∀ k, (((ψ k).toChartFlow (yk k) (w.point (σ (φ₀ k))).time).castDim (hn k)).Bounds
            r α) ∧
          (∀ k, Icc (((w.point (σ (φ₀ k))).time : ℝ) - r ^ 2)
            ((w.point (σ (φ₀ k))).time + r ^ 2) ⊆ (ψ k).openTimes) ∧
          (∀ k, ∃ ht : ((w.point (σ (φ₀ k))).time : ℝ) ∈ (ψ k).times,
            (ψ k).toSpaceTime (yk k, ⟨_, ht⟩) = w.point (σ (φ₀ k))) ∧
          ∃ (L : ChartFlowLimit
              (fun k => ((ψ k).toChartFlow (yk k) (w.point (σ (φ₀ k))).time).castDim (hn k))
              hr (terminalRadius n r / 8) (4 * (Real.sqrt (distortion n) * r)))
            (D : Realization (fun o => P (o.map σ)) (C.reindex (Option.map σ)) J H L
              (fun k => ((w.point (σ (φ₀ k))).time : ℝ)) xInf (fun k => w.point (σ k))),
            Realization.IsChartRealization (P := fun o => P (o.map σ))
                (C := C.reindex (Option.map σ)) (xs := fun k => w.point (σ k)) (φ₀ := φ₀)
                (L := L) ψ hn yk D ∧
              D.MassPos ∧ D.UniformShape δu ρu A' := by
  obtain ⟨r, α, hr, hα, hwin⟩ := w.exists_uniform_chartFlows_window hS hlt
  have hne : (Finset.range (⌊(H : ℝ) / 4⌋₊ + 1)).Nonempty :=
    ⟨0, Finset.mem_range.2 (Nat.succ_pos _)⟩
  -- times `s₀ < t(x_∞) < s'` of `I^∞` and the window margin, fixed before `σ`
  obtain ⟨s₀, hs₀, hs₀T⟩ := hS.leftOpen none xInf.time ((P none).subset xInf.time.2)
  obtain ⟨s', hs', hTs'⟩ := hlt
  have hδw : 0 < windowMargin s₀ xInf.time s' (r ^ 2 / 3) :=
    windowMargin_pos hs₀T hTs' (by positivity)
  have hδw12 : windowMargin s₀ xInf.time s' (r ^ 2 / 3) ≤ r ^ 2 / 3 / 4 := min_le_right _ _
  -- the radius of S4X, the mass of `X^∞` at radius `ρ/4`, and a real mass below it
  obtain ⟨ρ, hρ, hρr⟩ : ∃ ρ : ℝ, 0 < ρ ∧
      ∀ d ∈ Finset.range (⌊(H : ℝ) / 4⌋₊ + 1), ρ ≤ forwardMassRadius d r :=
    ⟨_, (Finset.lt_inf'_iff hne).2 fun d _ => forwardMassRadius_pos d hr,
      fun d hd => Finset.inf'_le _ hd⟩
  obtain ⟨m₃, hm₃, δ₃, hδ₃, hS3⟩ :=
    (P none).exists_measure_ball_ge_of_isHCenter H xInf.time xInf.point (by positivity : 0 < ρ / 4)
  obtain ⟨m, -, hm0, hmm₃⟩ := ENNReal.lt_iff_exists_real_btwn.1 hm₃
  have hm : 0 < m := ENNReal.ofReal_pos.1 hm0
  -- the forward time `Δ = δu`, the radius `ρu` and the ratio bound `A'`
  obtain ⟨Δ, hΔ, hΔw, hΔf⟩ : ∃ Δ : ℝ, 0 < Δ ∧ Δ ≤ windowMargin s₀ xInf.time s' (r ^ 2 / 3) / 2 ∧
      ∀ d ∈ Finset.range (⌊(H : ℝ) / 4⌋₊ + 1),
        Δ ≤ forwardMassTime.{u} H (uniformStageBallRadius d r) ρ m :=
    ⟨_, lt_min (half_pos hδw) ((Finset.lt_inf'_iff hne).2 fun d _ =>
        forwardMassTime_pos (uniformStageBallRadius_pos hr) hρ hm),
      min_le_left _ _, fun d hd => (min_le_right _ _).trans (Finset.inf'_le _ hd)⟩
  obtain ⟨ρu, hρu, hρuL⟩ : ∃ ρu : ℝ, 0 < ρu ∧
      ∀ d ∈ Finset.range (⌊(H : ℝ) / 4⌋₊ + 1), ρu ≤ uniformLimitBallRadius d r :=
    ⟨_, (Finset.lt_inf'_iff hne).2 fun d _ => uniformLimitBallRadius_pos hr,
      fun d hd => Finset.inf'_le _ hd⟩
  obtain ⟨A', hA', hA'R⟩ : ∃ A' : ℝ, 0 < A' ∧
      ∀ d ∈ Finset.range (⌊(H : ℝ) / 4⌋₊ + 1),
        4 * (r ^ 2 / 3) / uniformRoomRadius d r ^ 2 ≤ A' := by
    refine ⟨(Finset.range (⌊(H : ℝ) / 4⌋₊ + 1)).sup' hne
      fun d => 4 * (r ^ 2 / 3) / uniformRoomRadius d r ^ 2, ?_, fun d hd => Finset.le_sup'
        (fun d => 4 * (r ^ 2 / 3) / uniformRoomRadius d r ^ 2) hd⟩
    have h0 := uniformRoomRadius_pos (n := 0) hr
    exact (by positivity : (0 : ℝ) < 4 * (r ^ 2 / 3) / uniformRoomRadius 0 r ^ 2).trans_le
      (Finset.le_sup' (fun d => 4 * (r ^ 2 / 3) / uniformRoomRadius d r ^ 2)
        (Finset.mem_range.2 (Nat.succ_pos _)))
  refine ⟨r, hr, α, Δ, ρu, A', hα, hΔ, hρu, hA', fun σ hσ => ?_⟩
  -- the chart data along `σ` and UC-B's realization of uniform shape
  obtain ⟨n, hnN, φ₀, hφ₀, hk⟩ := hwin σ hσ
  have hnle : n ≤ ⌊(H : ℝ) / 4⌋₊ := Nat.lt_succ_iff.1 (Finset.mem_range.1 hnN)
  choose ψ hn yk ht happ hb hwk using hk
  have hconv := (pointConvergesWithin_congr (extend_comp σ xInf w.point) J).mp
    (w.converges.comp_strictMono hσ)
  obtain ⟨L, D, hC, hlo, hhi, -, hρ₀, hratio, hρu₀, hK, hsp, hUC6, -⟩ :=
    exists_chartRealization_of_chartFlows_uniformShape (P := fun o => P (o.map σ))
      (C := C.reindex (Option.map σ)) (xs := fun k => w.point (σ k)) (hS.comp_strictMono hσ)
      hconv hs₀ hs' hs₀T hTs' hr hα hφ₀ ψ hn yk ht happ hb hwk
  have hshD : D.UniformShape (windowMargin s₀ xInf.time s' (r ^ 2 / 3))
      (uniformLimitBallRadius n r) (4 * (r ^ 2 / 3) / uniformRoomRadius n r ^ 2) :=
    ⟨hlo, hhi, hratio, hρu₀, hUC6⟩
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · -- dimension `0`: no shrink
    exact ⟨n, hnle, φ₀, hφ₀, ψ, hn, yk, hb, hwk, fun k => ⟨ht k, happ k⟩, L, D, hC,
      D.massPos_of_dim_eq_zero fun k => (hC.dim_eq k).trans h0,
      hshD.mono (by linarith) (hρuL n hnN) (hA'R n hnN)⟩
  -- dimension `n ≠ 0`: IC-45's density limit, UC3 and the explicit CP-M.4
  have : NeZero n := ⟨hpos.ne'⟩
  have : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
    ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne n⟩
  have : LocallyConnectedSpace L.domain :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin n)) L.domain
  obtain ⟨hsol, hslab, hreg, hu, hPDE, hu0, hmass⟩ :=
    chartFlowDensity_spec (P := fun o => P (o.map σ)) (φ₀ := φ₀) hr ψ hn yk
      (fun k => ((w.point (σ (φ₀ k))).time : ℝ)) hb hwk
  obtain ⟨φ, v, hφ, hvs, -, hvu, -, hvpde, hv0⟩ :=
    L.exists_density_smooth_limit (fun k => hsol (L.sub k)) hslab hreg _ zero_le_one
      (fun k => hu (L.sub k)) (fun k => hPDE (L.sub k)) (fun k => hu0 (L.sub k))
      (fun k σ' hσ' => (setLIntegral_le_lintegral _ _).trans (hmass (L.sub k) σ' hσ'))
  have hΔD : (xInf.time : ℝ) + Δ < D.hi := by linarith [hshD.le_hi]
  have hvpos := D.density_limit_pos_forward hb hK hsp.ge hρ₀.ge _
    hC.measurableEmbedding_slice (hC.comap_slice_eq_withDensity hwk) hφ hvs hvu hvpde hv0 hρ
    (hρr n hnN) hδ₃ hS3 hm hmm₃ hΔ (hΔf n hnN) hΔD
  have hr2 : 0 < r ^ 2 := pow_pos hr 2
  have ha : -(r ^ 2) / 6 < 0 := by linarith
  have hmp := D.massPos_shrink_restrict _ hC.measurableEmbedding_slice
    (hC.comap_slice_eq_withDensity hwk) hφ hvs.continuousOn hvu ha hΔ isOpen_connectedComponent
    mem_connectedComponent fun σ' hσ' q hq => by
      rw [isClosed_connectedComponent.closure_eq] at hq
      exact hvpos σ' ⟨by linarith [hσ'.1], hσ'.2⟩ q hq
  refine ⟨n, hnle, φ₀, hφ₀, ψ, hn, yk, hb, hwk, fun k => ⟨ht k, happ k⟩, L.restrict φ hφ, _,
    hC.shrink_restrict (le_max_left _ _) (min_le_left _ _) (D.time_mem_Ioo_max_min ha hΔ)
      (isOpen_connectedComponent.inter D.isOpen_space) inter_subset_right
      ⟨mem_connectedComponent, D.center_mem_space⟩ hφ, hmp, ?_⟩
  -- the uniform shape of the shrunk and restricted realization
  have hρM := uniformSpaceRadius_pos (n := n) hr
  have hcball : (⟨L.center, L.center_mem⟩ : L.domain) ∈
      riemannianBallOf (L.limit 0) ⟨L.center, L.center_mem⟩ (uniformSpaceRadius n r) := by
    change riemannianEDistOf _ _ _ < _
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.2 hρM
  have hsp' : riemannianBallOf (L.limit 0) (⟨L.center, L.center_mem⟩ : L.domain)
      (uniformSpaceRadius n r) ⊆
        connectedComponent (⟨L.center, L.center_mem⟩ : L.domain) ∩ D.space := fun z hz =>
    ⟨(isPathConnected_riemannianBallOf _ _ hρM).isConnected.isPreconnected
      |>.subset_connectedComponent hcball hz, hsp.ge hz⟩
  refine Realization.UniformShape.mono (δu := Δ) (ρu := uniformLimitBallRadius n r) (A' := A')
    ⟨?_, ?_, ?_, ?_, fun w' hw' => ?_⟩ le_rfl (hρuL n hnN) le_rfl
  · change max D.lo ((xInf.time : ℝ) + -(r ^ 2) / 6) ≤ (xInf.time : ℝ) - Δ
    exact max_le (hshD.lo_le.trans (by linarith)) (by linarith)
  · change (xInf.time : ℝ) + Δ ≤ min D.hi ((xInf.time : ℝ) + Δ)
    exact le_min hΔD.le le_rfl
  · change 4 * (min D.hi ((xInf.time : ℝ) + Δ) - max D.lo ((xInf.time : ℝ) + -(r ^ 2) / 6)) /
      D.ρ₀ ^ 2 ≤ A'
    refine le_trans ?_ (hratio.trans (hA'R n hnN))
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
    linarith [min_le_left D.hi ((xInf.time : ℝ) + Δ),
      le_max_left D.lo ((xInf.time : ℝ) + -(r ^ 2) / 6)]
  · exact hρu₀
  · exact Realization.isCompact_closedBall_limitMetric_subset_space _ hb
      (uniformSpaceRadius_pos hr) (by linarith [uniformSpaceRadius_le n r]) hK hsp' hw'

/-- **UC4: the chart realization with `MassPos`, uniformly in the subsequence** (status P; the
`σ`-uniform form of `Witness.exists_pointed_chartRealization_massPos`). In the setting of
Section 9.4, let the convergence be smooth at `x_∞` (witness `w`) with `t(x_∞) < sup I^∞`. Then
there are `r, α, δu, ρu, A' > 0` such that along EVERY subsequence `σ` there are a dimension `n`,
a subsequence `φ₀`, regular charts `ψ k` of `X^{σ (φ₀ k)}` of dimension `n` with chart points
`yk k`, whose chart flows satisfy the bounds of Definition 9.20 at `(r, α)` (`hb`), whose time
intervals are neighbourhoods of `[t(x_{σ (φ₀ k)}) - r², t(x_{σ (φ₀ k)}) + r²]` (`hwk`) and with
`ψ k (yk k, t(x_{σ (φ₀ k)})) = x_{σ (φ₀ k)}` (`happ`), a local flow limit `L` of the chart flows
(UC0's capture and ball radii) and a realization `D` of `L` for the data reindexed along `σ`
which is the chart realization of the chart data, satisfies `MassPos`, and has the uniform shape
`(δu, ρu, A')`: its window contains `[t(x_∞) - δu, t(x_∞) + δu]`, `4 (hi - lo)/ρ₀² ≤ A'`,
`ρu ≤ ρ₀`, and at every window time the closed `g'_w`-ball of radius `ρu` about the centre is
compact and lies in `M'`. The parameters `r, α, δu, ρu, A'` depend only on the witness, on `H`
and on `X^∞`; only `n` (among `d ≤ ⌊H/4⌋`) and the chart data depend on `σ`. The corollary of
`Witness.exists_uniform_chartRealization_massPos_dim_le` that forgets the dimension bound. -/
theorem Witness.exists_uniform_chartRealization_massPos (hS : Setting P C J H)
    (w : Witness C J hI hIn hcompat xInf) (hlt : ∃ s ∈ I none, (xInf.time : ℝ) < s) :
    ∃ (r : ℝ) (hr : 0 < r) (α δu ρu A' : ℝ), 0 < α ∧ 0 < δu ∧ 0 < ρu ∧ 0 < A' ∧
      ∀ σ : ℕ → ℕ, StrictMono σ →
      ∃ (n : ℕ) (φ₀ : ℕ → ℕ), StrictMono φ₀ ∧
        ∃ (ψ : ∀ k, (P (some (σ (φ₀ k)))).flow.RegularChart) (hn : ∀ k, (ψ k).dim = n)
          (yk : ∀ k, (ψ k).Carrier),
          (∀ k, (((ψ k).toChartFlow (yk k) (w.point (σ (φ₀ k))).time).castDim (hn k)).Bounds
            r α) ∧
          (∀ k, Icc (((w.point (σ (φ₀ k))).time : ℝ) - r ^ 2)
            ((w.point (σ (φ₀ k))).time + r ^ 2) ⊆ (ψ k).openTimes) ∧
          (∀ k, ∃ ht : ((w.point (σ (φ₀ k))).time : ℝ) ∈ (ψ k).times,
            (ψ k).toSpaceTime (yk k, ⟨_, ht⟩) = w.point (σ (φ₀ k))) ∧
          ∃ (L : ChartFlowLimit
              (fun k => ((ψ k).toChartFlow (yk k) (w.point (σ (φ₀ k))).time).castDim (hn k))
              hr (terminalRadius n r / 8) (4 * (Real.sqrt (distortion n) * r)))
            (D : Realization (fun o => P (o.map σ)) (C.reindex (Option.map σ)) J H L
              (fun k => ((w.point (σ (φ₀ k))).time : ℝ)) xInf (fun k => w.point (σ k))),
            Realization.IsChartRealization (P := fun o => P (o.map σ))
                (C := C.reindex (Option.map σ)) (xs := fun k => w.point (σ k)) (φ₀ := φ₀)
                (L := L) ψ hn yk D ∧
              D.MassPos ∧ D.UniformShape δu ρu A' := by
  obtain ⟨r, hr, α, δu, ρu, A', hα, hδu, hρu, hA', h⟩ :=
    w.exists_uniform_chartRealization_massPos_dim_le hS hlt
  refine ⟨r, hr, α, δu, ρu, A', hα, hδu, hρu, hA', fun σ hσ => ?_⟩
  obtain ⟨n, -, h'⟩ := h σ hσ
  exact ⟨n, h'⟩

end Bamler.MetricFlow.SmoothConvergence

end
