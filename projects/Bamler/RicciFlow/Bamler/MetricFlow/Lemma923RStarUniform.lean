/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.Lemma923ChartUniformMassPos
import RicciFlow.Bamler.MetricFlow.Lemma923RStarWitness
import RicciFlow.Bamler.MetricFlow.Lemma923RStarDensity
import RicciFlow.Bamler.MetricFlow.Lemma923RStarMass

/-!
# RS-D1: UC4 with constants fixed by `(H, α)`

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Section 9.4,
Lemma 9.23 (`Lem_smooth_conv_local`, arXiv v2 `synthflow31-arxiv-2.tex`, l.5465–5476), the
clause on `r_*(α)`, and Claim 9.23.2 (`Cl_inf_vp_positive`, l.5540–5592). In the proof
(l.5477–5481) the radius `r_*` depends on `α` only. This file is checkpoint RS-D1 of the
`r_*(α)` lane (the project notes §1 step 4, §2): UC4
(`Witness.exists_uniform_chartRealization_massPos_dim_le`) rerun with every constant chosen
before the setting, from `(H, α)` alone, under the hypotheses of the margin form of the
`r_*(α)` clause.

## The constants

All are fixed by `(H, α)`, before the setting. The dimensions of the charts are the
`d ≤ ⌊H/4⌋` (Proposition 9.18), so every constant is a minimum (or maximum) over them.
- The chart scale `r` and the volume constant `α₀` of Definition 9.20 are those of RS-A
  (`exists_param_chartFlows_window`).
- The window floor is `w₀ = min (α/2) (r²/12)`. The margins give times `s₀ ≤ t(x_∞) - α` and
  `s' ≥ t(x_∞) + α` of `I^∞`, so UC-B's window margin `windowMargin s₀ t(x_∞) s' (r²/3)` is at
  least `w₀`. The times `s₀, s'` depend on the setting; `w₀` does not.
- The mass radius is `ρ = min_d forwardMassRadius d r`.
- The density radius is `c₁ d = min (densityRadius d r α₀ α) (min (ρ/4) (r/4))` (RS-B), so
  `c₁ d ≤ ρ/2` and `c₁ d < r/2`.
- The mass is `m = min_d stageMassConstOf d r α₀ α (c₁ d)` (RS-C). It replaces UC4's mass `m₃`
  of `X^∞`, which is not uniform.
- The forward time is `δu = min (w₀/2) (min_d forwardMassTime H (uniformStageBallRadius d r) ρ m)`.
- As in UC4, `ρu = min_d uniformLimitBallRadius d r` and
  `A' = max_d 4 (r²/3)/uniformRoomRadius d r²`.

## The construction along `σ`

As in UC4, with the explicit times `s₀, s'` of the margins in UC-B
(`exists_chartRealization_of_chartFlows_uniformShape`). In dimension `n ≠ 0` the mass input of
UC3 comes from the stages: the eventual density bound `vⁱ(xᵢ) ≥ α` along `σ`, Lemma U at the
radius `c₁ n` and RS-C (`Realization.stageMass_of_densityModulus`) give the stage mass
`stageMassConstOf n r α₀ α (c₁ n) ≥ m` at the radius `ρ`. RS-D0
(`Realization.density_limit_pos_forward_of_stageMass`) then gives `v > 0` up to the forward time
`δu`, and CP-M.4 (`Realization.massPos_shrink_restrict`) and the shape follow as in UC4.

## Main results

- `Witness.exists_param_chartRealization_massPos`: UC4 with `(H, α)` constants. For every `H`
  and `α > 0` there are `r, α₀, δu, ρu, A' > 0` such that in every setting of Section 9.4 with
  constant `H`, for every witness of smooth convergence at `x_∞` of scale in `[α, α⁻¹]` with
  `liminf |B(xᵢ, r)| ≥ α`, eventually `vⁱ(xᵢ) ≥ α`, and times of `I^∞` at most `t(x_∞) - α` and
  at least `t(x_∞) + α`, along every subsequence `σ` there is a chart realization with
  `MassPos` and the uniform shape `(δu, ρu, A')`.

## Labels

**P.** The two time margins are hypotheses of the margin form; they are not a ground for C.
Without them the parametric UC4 "`δu ≥ δ₀(H, α)`" is false: a realization of uniform shape
`(δu, ρu, A')` has `δu` of time room in `I^∞` on both sides of `t(x_∞)`
(`Lemma923Map.Realization.UniformShape.forward_room` and `…backward_room` in
`Lemma923RStarStatement`). No D, no K.
-/

open Set Filter MeasureTheory Topology
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Geometry RicciFlow.Geometry.LocalFlowLimitAdapter
open RicciFlow.Analysis.Heat.SmoothKernel (borelOf)
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

universe u v

namespace Bamler.MetricFlow.SmoothConvergence

open ChartFlow Lemma923Map

attribute [local instance] borelOf
attribute [-instance] Subtype.instMeasurableSpace

/-- **UC4 with `(H, α)` constants: the chart realization with `MassPos` and a uniform shape,
fixed before the setting** (RS-D1; status P). For every `H` and `α > 0` there are
`r, α₀, δu, ρu, A' > 0` such that the following holds in every setting of Section 9.4 with
constant `H`. Let `w` be a witness of smooth convergence at `x_∞` with the following properties:
- its scale `R` lies in `[α, α⁻¹]`, and `liminf |B(xᵢ, R)| ≥ α`;
- eventually `vⁱ(xᵢ) ≥ α` (the densities of the conjugate flows at the points);
- `I^∞` contains a time at most `t(x_∞) - α` and a time at least `t(x_∞) + α`.

Then along EVERY subsequence `σ` the conclusion of
`Witness.exists_uniform_chartRealization_massPos_dim_le` holds with these constants. That is,
there are a dimension `n ≤ ⌊H/4⌋`, a subsequence `φ₀`, and regular charts `ψ k` of
`X^{σ (φ₀ k)}` of dimension `n` with chart points `yk k`. Their chart flows satisfy the bounds
of Definition 9.20 at `(r, α₀)`, their windows contain `[t(x_k) - r², t(x_k) + r²]`, and
`ψ k (yk k, t(x_{σ (φ₀ k)})) = x_{σ (φ₀ k)}`. There are also a local flow limit `L` of the
chart flows and a chart realization `D` of `L` for the data reindexed along `σ` with `MassPos`
and the uniform shape `(δu, ρu, A')`.

The mass input of UC3 comes from the density bound at the stages (RS-B, RS-C), not from `X^∞`.
The two margins are hypotheses: without them no `δu` depending only on `(H, α)` exists
(`Lemma923Map.Realization.UniformShape.forward_room`). -/
theorem Witness.exists_param_chartRealization_massPos (H : ℝ≥0) {α : ℝ} (hα : 0 < α) :
    ∃ (r : ℝ) (hr : 0 < r) (α₀ δu ρu A' : ℝ), 0 < α₀ ∧ 0 < δu ∧ 0 < ρu ∧ 0 < A' ∧
    ∀ {I : Option ℕ → Set ℝ} (P : ∀ o, MetricFlowPair.{u} (I o)) {A : Set ℝ}
      (C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A) (J : Set ℝ),
      Setting P C J H → ∀ (hI : ∀ o, (P o).times.OrdConnected)
      (hIn : ∀ o, (P o).times.Nontrivial) (hcompat : RegularPartsCompatible P)
      (xInf : (P none).flow.SpaceTime) (w : Witness C J hI hIn hcompat xInf),
      α ≤ w.scale → w.scale ≤ α⁻¹ →
      ENNReal.ofReal α ≤
        liminf (fun n => regularBallVolume hI hIn hcompat (some n) (w.point n) w.scale) atTop →
      (∀ᶠ n in atTop, α ≤ nonterminalDensity (hI (some n)) (P (some n)).conjugate (w.point n)) →
      (∃ s ∈ I none, s ≤ (xInf.time : ℝ) - α) →
      (∃ s ∈ I none, (xInf.time : ℝ) + α ≤ s) →
      ∀ σ : ℕ → ℕ, StrictMono σ →
      ∃ n : ℕ, n ≤ ⌊(H : ℝ) / 4⌋₊ ∧ ∃ φ₀ : ℕ → ℕ, StrictMono φ₀ ∧
        ∃ (ψ : ∀ k, (P (some (σ (φ₀ k)))).flow.RegularChart) (hn : ∀ k, (ψ k).dim = n)
          (yk : ∀ k, (ψ k).Carrier),
          (∀ k, (((ψ k).toChartFlow (yk k) (w.point (σ (φ₀ k))).time).castDim (hn k)).Bounds
            r α₀) ∧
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
  -- RS-A: the chart scale `r` and the volume constant `α₀`
  obtain ⟨r, α₀, hr, hα₀, hwin⟩ := exists_param_chartFlows_window.{u, v} H hα
  have hne : (Finset.range (⌊(H : ℝ) / 4⌋₊ + 1)).Nonempty :=
    ⟨0, Finset.mem_range.2 (Nat.succ_pos _)⟩
  have hr2 : 0 < r ^ 2 := pow_pos hr 2
  -- the window floor `w₀ = min (α/2) (r²/12)`
  have hw₀ : 0 < min (α / 2) (r ^ 2 / 12) := lt_min (half_pos hα) (by positivity)
  -- the radius of the stage mass
  obtain ⟨ρ, hρ, hρr⟩ : ∃ ρ : ℝ, 0 < ρ ∧
      ∀ d ∈ Finset.range (⌊(H : ℝ) / 4⌋₊ + 1), ρ ≤ forwardMassRadius d r :=
    ⟨_, (Finset.lt_inf'_iff hne).2 fun d _ => forwardMassRadius_pos d hr,
      fun d hd => Finset.inf'_le _ hd⟩
  -- the density radius of Lemma U, below `ρ/4` and `r/4`
  obtain ⟨c₁, hc₁, hc₁ρ, hc₁r, hU⟩ : ∃ c₁ : ℕ → ℝ, (∀ d, 0 < c₁ d) ∧ (∀ d, c₁ d ≤ ρ / 2) ∧
      (∀ d, c₁ d < r / 2) ∧ ∀ d, ChartFlow.DensityModulus.{u} d hr α₀ α (c₁ d) :=
    ⟨fun d => min (ChartFlow.densityRadius.{u} d r α₀ α) (min (ρ / 4) (r / 4)),
      fun d => lt_min (ChartFlow.densityRadius_pos _ _ _ _) (by positivity),
      fun d => (min_le_right _ _).trans ((min_le_left _ _).trans (by linarith)),
      fun d => ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (by linarith),
      fun d => (ChartFlow.densityModulus_densityRadius d hr hα₀ hα).mono (min_le_left _ _)⟩
  -- the stage mass of RS-C, uniformly in the dimension
  obtain ⟨m, hm, hmS⟩ : ∃ m : ℝ, 0 < m ∧
      ∀ d ∈ Finset.range (⌊(H : ℝ) / 4⌋₊ + 1), m ≤ stageMassConstOf d r α₀ α (c₁ d) :=
    ⟨_, (Finset.lt_inf'_iff hne).2 fun d _ => stageMassConstOf_pos d hr hα₀ hα (hc₁ d),
      fun d hd => Finset.inf'_le _ hd⟩
  -- the forward time `Δ = δu`, the radius `ρu` and the ratio bound `A'`
  obtain ⟨Δ, hΔ, hΔw, hΔf⟩ : ∃ Δ : ℝ, 0 < Δ ∧ Δ ≤ min (α / 2) (r ^ 2 / 12) / 2 ∧
      ∀ d ∈ Finset.range (⌊(H : ℝ) / 4⌋₊ + 1),
        Δ ≤ forwardMassTime.{u} H (uniformStageBallRadius d r) ρ m :=
    ⟨_, lt_min (half_pos hw₀) ((Finset.lt_inf'_iff hne).2 fun d _ =>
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
  refine ⟨r, hr, α₀, Δ, ρu, A', hα₀, hΔ, hρu, hA', ?_⟩
  intro I P A C J hS hI hIn hcompat xInf w h1 h2 h4 hdens hm₀ hm₁ σ hσ
  -- RS-A's chart data along `σ`
  obtain ⟨n, hnN, φ₀, hφ₀, hk⟩ := hwin P C J hS hI hIn hcompat xInf w h1 h2 h4 hm₀ hm₁ σ hσ
  have hnle : n ≤ ⌊(H : ℝ) / 4⌋₊ := Nat.lt_succ_iff.1 (Finset.mem_range.1 hnN)
  choose ψ hn yk ht happ hb hwk using hk
  -- the explicit times of the margins and the window margin, at least `w₀`
  obtain ⟨s₀, hs₀, hs₀T⟩ := hm₀
  obtain ⟨s', hs', hTs'⟩ := hm₁
  have hwm : min (α / 2) (r ^ 2 / 12) ≤ windowMargin s₀ xInf.time s' (r ^ 2 / 3) :=
    le_min (le_min ((min_le_left _ _).trans (by linarith))
      ((min_le_left _ _).trans (by linarith))) ((min_le_right _ _).trans (by linarith))
  have hδw12 : windowMargin s₀ xInf.time s' (r ^ 2 / 3) ≤ r ^ 2 / 3 / 4 := min_le_right _ _
  -- UC-B's realization of uniform shape, with the explicit times
  have hconv := (pointConvergesWithin_congr (extend_comp σ xInf w.point) J).mp
    (w.converges.comp_strictMono hσ)
  obtain ⟨L, D, hC, hlo, hhi, -, hρ₀, hratio, hρu₀, hK, hsp, hUC6, -⟩ :=
    exists_chartRealization_of_chartFlows_uniformShape (P := fun o => P (o.map σ))
      (C := C.reindex (Option.map σ)) (xs := fun k => w.point (σ k)) (hS.comp_strictMono hσ)
      hconv hs₀ hs' (by linarith) (by linarith) hr hα₀ hφ₀ ψ hn yk ht happ hb hwk
  have hshD : D.UniformShape (windowMargin s₀ xInf.time s' (r ^ 2 / 3))
      (uniformLimitBallRadius n r) (4 * (r ^ 2 / 3) / uniformRoomRadius n r ^ 2) :=
    ⟨hlo, hhi, hratio, hρu₀, hUC6⟩
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · -- dimension `0`: no shrink
    exact ⟨n, hnle, φ₀, hφ₀, ψ, hn, yk, hb, hwk, fun k => ⟨ht k, happ k⟩, L, D, hC,
      D.massPos_of_dim_eq_zero fun k => (hC.dim_eq k).trans h0,
      hshD.mono (by linarith) (hρuL n hnN) (hA'R n hnN)⟩
  -- dimension `n ≠ 0`: IC-45's density limit, RS-C's stage mass, RS-D0 and CP-M.4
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
  -- RS-C: the stage mass at radius `ρ`, from `vⁱ(xᵢ) ≥ α` along `σ` and Lemma U
  obtain ⟨δ₄, hδ₄, hS4⟩ := Realization.stageMass_of_densityModulus
    (P := fun o => P (o.map σ)) (C := C.reindex (Option.map σ)) (xs := fun k => w.point (σ k))
    (D := D) (fun o => hI (o.map σ)) hC hα₀ hb hwk (hσ.tendsto_atTop.eventually hdens)
    (hc₁ n) (hc₁ρ n) (hc₁r n) (hU n)
  -- RS-D0: UC3 from the stage mass, weakened to the uniform mass `m`
  have hvpos := D.density_limit_pos_forward_of_stageMass hb hK hsp.ge hρ₀.ge _
    hC.measurableEmbedding_slice (hC.comap_slice_eq_withDensity hwk) hφ hvs hvu hvpde hv0 hρ
    (hρr n hnN) hm ⟨δ₄, hδ₄, fun w' hg hw₁ hw₂ => (hS4 w' hg hw₁ hw₂).mono fun _ hk =>
      (ENNReal.ofReal_le_ofReal (hmS n hnN)).trans hk⟩ hΔ (hΔf n hnN) hΔD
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
  -- the uniform shape of the shrunk and restricted realization, as in UC4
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

end Bamler.MetricFlow.SmoothConvergence

end
