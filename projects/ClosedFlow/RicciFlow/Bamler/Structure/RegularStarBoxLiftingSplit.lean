/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RegularParabolicBallCompactNbhdProof
import RicciFlow.Bamler.MetricFlow.ConvergenceChartDomainBounded
import RicciFlow.Bamler.MetricFlow.ConvergenceChartSubseq

/-! # (B) box lifting over three children: base point, slice lifting, worldline chaining

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Cl_rrm_conv_pt` (a) (l.4794–4806), citing
Bamler II, Theorem 9.21(c), Claim 9.21.1. The child (B) `RegularStarBoxLiftingStatement`
(`RegularStarPathLiftingCoreSplit.lean`) of `regularStarPathLiftingCore_of_children` is split,
with the depth radius `r = (s'' + s₁)/2` and the time slack `δ = (s₁² - s''²)/2`, into

* (B-i) `RegularStarBoxBaseStatement`: for large `k`, `X'_{ms k}` is regular and
  `|t_k - t(z)| ≤ δ` (`t_k = t(X'_{ms k})`);
* (B-ii) `RegularStarBoxSliceLiftStatement`: for large `k`, every `y ∈ B(X'_{ms k}, s'')` is a
  stage chart point `(K_j.chart k)(ψ^j_k(p), t_k)` with `p ∈ Q_j`, `t_k ∈ [α_j, β_j]`, whose limit
  counterpart `K_j.lim(p, t_k)` lies in `P(z; r)`;
* (B-iii) `RegularStarBoxChainStatement`: for large `k`, uniformly, a stage chart point
  `(K_j.chart k)(ψ^j_k(p), τ)` with `|τ - t(z)| ≤ δ` whose limit counterpart lies in `P(z; r)`
  survives in `ℛ^{ms k}` to every `t' ∈ [τ - s''², τ + s''²] ∩ I^{ms k}`, landing on a stage chart
  point of some box at the time `t'`.

Main results:
* `regularStarBoxBase` : (B-i) proved;
* `regularStarBoxLifting_of_children` : (B) ⇐ (B-i) + (B-ii) + (B-iii);
* `regularStarBoxLifting_of_sliceLift_chain` : (B) ⇐ (B-ii) + (B-iii);
* `nashRowLimitCurvatureRadiusFloor'_of_starBoxChildren` : B1-iii ⇐ (B-i) + (B-ii) + (B-iii);
* `nashRowLimitCurvatureRadiusFloor'_of_sliceLift_chain` : B1-iii ⇐ (B-ii) + (B-iii).

Not used: `NashRowStarCoverStatement'`, B / B1 / B1-ii, `Lem_tdrrm` (g), `Box216BridgeTransport`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter
open DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness RicciFlow.Geometry
open Bamler Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Topology NNReal Manifold

universe u uE
namespace RicciFlow.Bamler.Structure

/-! ## The three children -/

/-- **(B-i) The base point is regular, at a time near `t(z)`.** With the hypotheses of (B): for
large `k`, `X'_{ms k} ∈ ℛ^{ms k}` and `|t(X'_{ms k}) - t(z)| ≤ (s₁² - s''²)/2`.

*Source.* Bamler III `Cl_rrm_conv_pt` (a), l.4798–4800 (`x'_i → z ∈ R*`); Bamler II
Theorem 9.21(c).

*Why true.* `z ∈ P(z; s₁)` lies in a box interior: `z = K_j.lim(p_z, t(z))`. Along `ms` the
points `X'_{ms k}` still converge to `z` within `C` (subsequence of `hX'`), so `converges_iff`
of `K_j` (with `κ = id`) gives `X'_{ms k} = (K_j.chart k)(ψ^j_k(q_k), τ_k)` for large `k` with
`(q_k, τ_k) → (p_z, t(z))`. A regular chart lands in the regular part, and the time of
`(K_j.chart k)(·, τ_k)` is `τ_k → t(z)`, while `(s₁² - s''²)/2 > 0`.

*Size.* 50–80 lines (subsequence of `PointConvergesWithin`; regular chart image and time). -/
def RegularStarBoxBaseStatement : Prop :=
  ∀ {I : Option ℕ → Set ℝ} (P : ∀ o, MetricFlowPair.{u} (I o)) {A : Set ℝ}
    (C : MetricFlow.Correspondence.{u, u} (fun o => (P o).flow) A) (W : Set ℝ) (H : ℝ≥0)
    (hS : Setting P C W H) (hIn : ∀ o, (P o).times.Nontrivial),
    ∀ (z : (P none).flow.SpaceTime) (θ : ℝ), 0 < θ →
    (∃ a ∈ (P none).times, a < (z.time : ℝ) - θ ^ 2) →
    (∃ b ∈ (P none).times, (z.time : ℝ) + θ ^ 2 < b) →
    ∀ s' : ℝ, 0 < s' → s' < θ →
      RegularUnscathed hS.ordConnected_times hIn hS.regularPartsCompatible' none z s' →
      RegularCurvatureBound hS.ordConnected_times hIn hS.regularPartsCompatible' none z s' →
      regularParabolicBall hS.ordConnected_times hIn hS.regularPartsCompatible' none z s' ⊆
        smoothSet C W hS.ordConnected_times hIn hS.regularPartsCompatible' →
    ∀ X' : ∀ k, (P (some k)).flow.SpaceTime,
      C.PointConvergesWithin (fun o => (extend z X' o).time) (fun o => (extend z X' o).point) W →
    ∀ s'' s₁ : ℝ, 0 < s'' → s'' < s₁ → s₁ < s' →
    ∀ ms : ℕ → ℕ, StrictMono ms → ∀ (m : ℕ)
      (K : Fin m → ConvergenceChart (fun o => P (o.map ms)) (C.reindex (Option.map ms)) W)
      (Q : ∀ j, Set (K j).lim.Carrier) (α β : Fin m → ℝ),
      (∀ j, IsCompact (Q j)) → (∀ j, Icc (α j) (β j) ⊆ (K j).lim.openTimes) →
      (∀ j, ∀ p ∈ Q j, ∀ s (hs : s ∈ (K j).lim.times), s ∈ Icc (α j) (β j) →
        (K j).lim.toSpaceTime (p, ⟨s, hs⟩) ∈
          regularParabolicBall hS.ordConnected_times hIn hS.regularPartsCompatible' none z s') →
      (∀ x ∈ regularParabolicBall hS.ordConnected_times hIn hS.regularPartsCompatible' none z s₁,
        ∃ j, ∃ p ∈ interior (Q j), ∃ s ∈ Ioo (α j) (β j),
          ∃ hs : s ∈ (K j).lim.times, (K j).lim.toSpaceTime (p, ⟨s, hs⟩) = x) →
      ∀ᶠ k in atTop, X' (ms k) ∈ (P (some (ms k))).flow.regularPart ∧
        |((X' (ms k)).time : ℝ) - z.time| ≤ (s₁ ^ 2 - s'' ^ 2) / 2

/-- **(B-ii) Slice-path lifting through the boxes.** With the hypotheses of (B): for large `k`,
whenever `X'_{ms k}` is regular, every `y ∈ B(X'_{ms k}, s'')` (slice of `ℛ^{ms k}`) is the stage
chart point `(K_j.chart k)(ψ^j_k(p), t_k)` of some box `j`, with `p ∈ Q_j`, `t_k ∈ [α_j, β_j]`
a relatively interior stage time, and with limit counterpart `K_j.lim(p, t_k) ∈ P(z; (s'' + s₁)/2)`.

*Source.* Bamler III `Cl_rrm_conv_pt` (a), l.4800–4804; Bamler II Theorem 9.21(c) (chartwise
`converges_iff`, `metric_tendsto`) and Claim 9.21.1 (`TransitionsTendstoId`).

*Why true.* By (B-i)'s argument `X'_{ms k} = (K_{j₀}.chart k)(ψ(q_k), t_k)` with
`x'_k = K_{j₀}.lim(q_k, t_k) → z`. A `g_{t_k}`-path of length `< s''` from `X'_{ms k}` to `y`
lifts box by box through the injective local diffeomorphisms `ψ^j_k` (`C⁰`-close metrics by
`metric_tendsto`, uniformly on the compact `Q_j`; stage transitions close to the limit ones by
Claim 9.21.1 at the finitely many box pairs; a Lebesgue number of the cover of the compact
`cl B(z, r')`-worldline set, `s'' < r' < r`) to a `g^∞_{t_k}`-path of length `< s'' + o(1)` from
`x'_k`. So the endpoint `x = K_j.lim(p, t_k)` has `d_{t_k}(x, z(t_k)) < s'' + o(1)`; with
`|t_k - t(z)| → 0` and `|Rm| ≤ s'⁻²` on `P(z; s')` (bounded distortion of distances) its
worldline meets `t(z)` in `B(z, r)`, i.e. `x ∈ P(z; r)`. The lift never leaves the box
interiors since its limit points stay in `P(z; r) ⊆ P(z; s₁)`.

*Size.* 200–300 lines (to be split: one-box lift; box transitions; length comparison). -/
def RegularStarBoxSliceLiftStatement : Prop :=
  ∀ {I : Option ℕ → Set ℝ} (P : ∀ o, MetricFlowPair.{u} (I o)) {A : Set ℝ}
    (C : MetricFlow.Correspondence.{u, u} (fun o => (P o).flow) A) (W : Set ℝ) (H : ℝ≥0)
    (hS : Setting P C W H) (hIn : ∀ o, (P o).times.Nontrivial),
    ∀ (z : (P none).flow.SpaceTime) (θ : ℝ), 0 < θ →
    (∃ a ∈ (P none).times, a < (z.time : ℝ) - θ ^ 2) →
    (∃ b ∈ (P none).times, (z.time : ℝ) + θ ^ 2 < b) →
    ∀ s' : ℝ, 0 < s' → s' < θ →
      RegularUnscathed hS.ordConnected_times hIn hS.regularPartsCompatible' none z s' →
      RegularCurvatureBound hS.ordConnected_times hIn hS.regularPartsCompatible' none z s' →
      regularParabolicBall hS.ordConnected_times hIn hS.regularPartsCompatible' none z s' ⊆
        smoothSet C W hS.ordConnected_times hIn hS.regularPartsCompatible' →
    ∀ X' : ∀ k, (P (some k)).flow.SpaceTime,
      C.PointConvergesWithin (fun o => (extend z X' o).time) (fun o => (extend z X' o).point) W →
    ∀ s'' s₁ : ℝ, 0 < s'' → s'' < s₁ → s₁ < s' →
    ∀ ms : ℕ → ℕ, StrictMono ms → ∀ (m : ℕ)
      (K : Fin m → ConvergenceChart (fun o => P (o.map ms)) (C.reindex (Option.map ms)) W)
      (Q : ∀ j, Set (K j).lim.Carrier) (α β : Fin m → ℝ),
      (∀ j, IsCompact (Q j)) → (∀ j, Icc (α j) (β j) ⊆ (K j).lim.openTimes) →
      (∀ j, ∀ p ∈ Q j, ∀ s (hs : s ∈ (K j).lim.times), s ∈ Icc (α j) (β j) →
        (K j).lim.toSpaceTime (p, ⟨s, hs⟩) ∈
          regularParabolicBall hS.ordConnected_times hIn hS.regularPartsCompatible' none z s') →
      (∀ x ∈ regularParabolicBall hS.ordConnected_times hIn hS.regularPartsCompatible' none z s₁,
        ∃ j, ∃ p ∈ interior (Q j), ∃ s ∈ Ioo (α j) (β j),
          ∃ hs : s ∈ (K j).lim.times, (K j).lim.toSpaceTime (p, ⟨s, hs⟩) = x) →
      ∀ᶠ k in atTop, ∀ hX : X' (ms k) ∈ (P (some (ms k))).flow.regularPart,
        ∀ y ∈ (regularSpacetime hS.ordConnected_times hIn hS.regularPartsCompatible'
            (some (ms k))).sliceBall ⟨X' (ms k), hX⟩ s'',
          ∃ j, ∃ p ∈ Q j, ((X' (ms k)).time : ℝ) ∈ Icc (α j) (β j) ∧
            ∃ hs : ((X' (ms k)).time : ℝ) ∈ ((K j).chart k).openTimes,
            ∃ hl : ((X' (ms k)).time : ℝ) ∈ (K j).lim.times,
              (K j).lim.toSpaceTime (p, ⟨_, hl⟩) ∈ regularParabolicBall hS.ordConnected_times hIn
                hS.regularPartsCompatible' none z ((s'' + s₁) / 2) ∧
              (y : (P (some (ms k))).flow.SpaceTime) =
                ((K j).chart k).toSpaceTime ((K j).toCarrier k p, ⟨_, hs.1⟩)

/-- **(B-iii) Chaining stage worldlines across the boxes.** With the hypotheses of (B) (the
sequence `X'` is not needed): for large `k`, uniformly in the box `j`, `p ∈ Q_j` and the time
`τ ∈ [α_j, β_j]` (a relatively interior stage time) with `|τ - t(z)| ≤ (s₁² - s''²)/2` and limit
counterpart `K_j.lim(p, τ) ∈ P(z; (s'' + s₁)/2)`, the stage point
`y = (K_j.chart k)(ψ^j_k(p), τ)` of `ℛ^{ms k}` survives to every
`t' ∈ [τ - s''², τ + s''²] ∩ I^{ms k}`, and `y(t') = (K_{j'}.chart k)(ψ^{j'}_k(p'), t')` for some
`j'`, `p' ∈ Q_{j'}`, `t' ∈ [α_{j'}, β_{j'}]` a relatively interior stage time.

*Source.* Bamler III `Cl_rrm_conv_pt` (a), l.4804–4806; Bamler II Claim 9.21.1
(`TransitionsTendstoId`).

*Why true.* Put `r = (s'' + s₁)/2`. `K_j.lim(p, τ) = v(τ)` with `v ∈ B(z, r)`; since
`[τ - s''², τ + s''²] ⊆ [t(z) - s₁² + δ, t(z) + s₁² - δ]` (`δ = (s₁² - s''²)/2`) and
`P(z; s')` is unscathed, the limit worldline of `v` over the window stays in the compact set
`L_r = {v(t') : v ∈ cl B(z, r), |t' - t(z)| ≤ s₁² - δ} ⊆ P(z; s₁)`, covered by the open box
interiors, with a Lebesgue number `η` (in space and time). Stage chart worldlines `t ↦
(K_j.chart k)(q, t)` are worldlines of `∂_t`; when the limit worldline leaves box `j`, it is
`η`-inside another box `j'`, and Claim 9.21.1 (uniform on the compact `Q_j`, finitely many box
pairs) passes the stage point to `(K_{j'}.chart k)(ψ^{j'}_k(p'_k), ·)` with `p'_k` within `o(1)` of
the limit transition. At most `2 s''² / η` transitions occur, so the accumulated drift is `o(1)`
and the drifted limit worldlines stay within `η/2` of `L_r` for large `k`.

*Size.* 200–300 lines (to be split: worldlines of stage charts; one uniform transition;
induction over the finitely many transitions). -/
def RegularStarBoxChainStatement : Prop :=
  ∀ {I : Option ℕ → Set ℝ} (P : ∀ o, MetricFlowPair.{u} (I o)) {A : Set ℝ}
    (C : MetricFlow.Correspondence.{u, u} (fun o => (P o).flow) A) (W : Set ℝ) (H : ℝ≥0)
    (hS : Setting P C W H) (hIn : ∀ o, (P o).times.Nontrivial),
    ∀ (z : (P none).flow.SpaceTime) (θ : ℝ), 0 < θ →
    (∃ a ∈ (P none).times, a < (z.time : ℝ) - θ ^ 2) →
    (∃ b ∈ (P none).times, (z.time : ℝ) + θ ^ 2 < b) →
    ∀ s' : ℝ, 0 < s' → s' < θ →
      RegularUnscathed hS.ordConnected_times hIn hS.regularPartsCompatible' none z s' →
      RegularCurvatureBound hS.ordConnected_times hIn hS.regularPartsCompatible' none z s' →
      regularParabolicBall hS.ordConnected_times hIn hS.regularPartsCompatible' none z s' ⊆
        smoothSet C W hS.ordConnected_times hIn hS.regularPartsCompatible' →
    ∀ s'' s₁ : ℝ, 0 < s'' → s'' < s₁ → s₁ < s' →
    ∀ ms : ℕ → ℕ, StrictMono ms → ∀ (m : ℕ)
      (K : Fin m → ConvergenceChart (fun o => P (o.map ms)) (C.reindex (Option.map ms)) W)
      (Q : ∀ j, Set (K j).lim.Carrier) (α β : Fin m → ℝ),
      (∀ j, IsCompact (Q j)) → (∀ j, Icc (α j) (β j) ⊆ (K j).lim.openTimes) →
      (∀ j, ∀ p ∈ Q j, ∀ s (hs : s ∈ (K j).lim.times), s ∈ Icc (α j) (β j) →
        (K j).lim.toSpaceTime (p, ⟨s, hs⟩) ∈
          regularParabolicBall hS.ordConnected_times hIn hS.regularPartsCompatible' none z s') →
      (∀ x ∈ regularParabolicBall hS.ordConnected_times hIn hS.regularPartsCompatible' none z s₁,
        ∃ j, ∃ p ∈ interior (Q j), ∃ s ∈ Ioo (α j) (β j),
          ∃ hs : s ∈ (K j).lim.times, (K j).lim.toSpaceTime (p, ⟨s, hs⟩) = x) →
      ∀ᶠ k in atTop, ∀ τ : ℝ, |τ - z.time| ≤ (s₁ ^ 2 - s'' ^ 2) / 2 →
        ∀ j, ∀ p ∈ Q j, τ ∈ Icc (α j) (β j) →
        ∀ (hs : τ ∈ ((K j).chart k).openTimes) (hl : τ ∈ (K j).lim.times),
          (K j).lim.toSpaceTime (p, ⟨τ, hl⟩) ∈ regularParabolicBall hS.ordConnected_times hIn
            hS.regularPartsCompatible' none z ((s'' + s₁) / 2) →
        ∀ y : (P (some (ms k))).flow.regularPart,
          (y : (P (some (ms k))).flow.SpaceTime) =
            ((K j).chart k).toSpaceTime ((K j).toCarrier k p, ⟨τ, hs.1⟩) →
        ∀ t' ∈ Icc (τ - s'' ^ 2) (τ + s'' ^ 2) ∩ (P (some (ms k))).times,
          ∃ j', ∃ p' ∈ Q j', t' ∈ Icc (α j') (β j') ∧ ∃ hs' : t' ∈ ((K j').chart k).openTimes,
            ∃ w, (regularSpacetime hS.ordConnected_times hIn hS.regularPartsCompatible'
                (some (ms k))).SurvivesTo y t' w ∧
              (w : (P (some (ms k))).flow.SpaceTime) =
                ((K j').chart k).toSpaceTime ((K j').toCarrier k p', ⟨t', hs'.1⟩)

/-! ## (B-i) proved -/

/-- **(B-i) proved.** `z ∈ P(z; s₁)` is `K_j.lim(p, s)` with `s ∈ (α_j, β_j)`; the chart times
of `K_j.lim` are a neighbourhood of `s` (relatively, and `s = t(z)` is interior to `I^∞`). Along
`ms` the points `X'_{ms k}` converge to `z` (`comp_strictMono`), so the placement lemma
`exists_coords_of_pointConvergesWithin` gives `X'_{ms k} = (K_j.chart k)(ψ(q_k), τ_k)` with
`τ_k → s`; for large `k` a ball around `s` inside the limit chart times lies in the stage chart
times (`eventually_embedding`), so the stage chart is a regular chart at `X'_{ms k}`. -/
theorem regularStarBoxBase : RegularStarBoxBaseStatement.{u} := by
  intro I P A C W H hS hIn z θ _ ha hb s' _ _ hun _ _ X' hX' s'' s₁ hs'' hs''₁ _ ms hms m K Q α β _
    hαβ _ hcov
  obtain ⟨hz, -⟩ := hun
  set R := regularSpacetime hS.ordConnected_times hIn hS.regularPartsCompatible' none
  have hzP : z ∈ regularParabolicBall hS.ordConnected_times hIn hS.regularPartsCompatible'
      none z s₁ := by
    rw [regularParabolicBall, dite_eq_left hz]
    exact ⟨⟨z, hz⟩, R.mem_parabolicNbhd.2 ⟨⟨z, hz⟩, R.mem_sliceBall_self (by linarith),
      R.time ⟨z, hz⟩, ⟨sub_le_self _ (sq_nonneg _), le_add_of_nonneg_right (sq_nonneg _)⟩,
      R.survivesTo_self _⟩, rfl⟩
  obtain ⟨j, p, -, s, hsαβ, hs, hpz⟩ := hcov z hzP
  obtain ⟨a₀, ha₀, ha₀'⟩ := ha
  obtain ⟨b₀, hb₀, hb₀'⟩ := hb
  have hzs : (z.time : ℝ) = s := by rw [← hpz]; rfl
  have hInhds : (P none).times ∈ 𝓝 s :=
    mem_of_superset (Ioo_mem_nhds (a := a₀) (b := b₀) (by nlinarith [sq_nonneg θ])
      (by nlinarith [sq_nonneg θ]))
      ((Ioo_subset_Icc_self).trans ((hS.ordConnected_times none).out ha₀ hb₀))
  have hlim : (K j).lim.times ∈ 𝓝 s := by
    have h1 : (K j).lim.times ∈ 𝓝[(P none).times] s := ((hαβ j) (Ioo_subset_Icc_self hsαβ)).2
    rwa [nhdsWithin_eq_nhds.2 hInhds] at h1
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hlim
  have hconv := (pointConvergesWithin_congr (extend_comp ms z X') W).mp
    (hX'.comp_strictMono hms)
  rw [← hpz] at hconv
  obtain ⟨q, hqev, hq⟩ :=
    (K j).exists_coords_of_pointConvergesWithin p ⟨s, hs⟩ (fun n => X' (ms n)) hconv
  have hq2 : Tendsto (fun n => (q n).2) atTop (𝓝 s) := (continuous_snd.tendsto _).comp hq
  have hδ : 0 < (s₁ ^ 2 - s'' ^ 2) / 2 := by nlinarith
  filter_upwards [hqev, (K j).eventually_embedding,
    hq2.eventually (Metric.ball_mem_nhds s (lt_min hε hδ))] with n hn' hemb hd
  obtain ⟨hn, -, hxeq⟩ := hn'
  obtain ⟨hsub', -, -⟩ := hemb
  have ht : ((X' (ms n)).time : ℝ) = (q n).2 := by rw [← hxeq]; rfl
  have hdist : dist (q n).2 s < min ε ((s₁ ^ 2 - s'' ^ 2) / 2) := hd
  have hmem : (q n).2 ∈ Metric.ball s ε :=
    Metric.mem_ball.2 (hdist.trans_le (min_le_left _ _))
  refine ⟨⟨(K j).chart n, ?_, _, hxeq⟩, ?_⟩
  · rw [ht]
    exact mem_nhdsWithin_of_mem_nhds
      (mem_of_superset (Metric.isOpen_ball.mem_nhds hmem) (hball.trans hsub'))
  · rw [ht, hzs, ← Real.dist_eq]
    exact (hdist.trans_le (min_le_right _ _)).le

/-! ## The glue -/

/-- **(B) ⇐ (B-i) + (B-ii) + (B-iii).** For large `k`, (B-i) gives `X'_{ms k}` regular with
`|t_k - t(z)| ≤ δ`; (B-ii) writes each `y ∈ B(X'_{ms k}, s'')` as a stage chart point at the time
`t_k` with limit counterpart in `P(z; (s'' + s₁)/2)`; (B-iii) at `τ = t_k` chains its stage
worldline to every `t' ∈ [t_k - s''², t_k + s''²] ∩ I^{ms k}`. -/
theorem regularStarBoxLifting_of_children
    (hBi : RegularStarBoxBaseStatement.{u}) (hBii : RegularStarBoxSliceLiftStatement.{u})
    (hBiii : RegularStarBoxChainStatement.{u}) : RegularStarBoxLiftingStatement.{u} := by
  intro I P A C W H hS hIn z θ hθ ha hb s' hs' hs'θ hun hcurv hsub X' hX' s'' s₁ hs'' hs''₁ hs₁
    ms hms m K Q α β hQ hαβ himg hcov
  filter_upwards [hBi P C W H hS hIn z θ hθ ha hb s' hs' hs'θ hun hcurv hsub X' hX' s'' s₁ hs''
      hs''₁ hs₁ ms hms m K Q α β hQ hαβ himg hcov,
    hBii P C W H hS hIn z θ hθ ha hb s' hs' hs'θ hun hcurv hsub X' hX' s'' s₁ hs'' hs''₁ hs₁
      ms hms m K Q α β hQ hαβ himg hcov,
    hBiii P C W H hS hIn z θ hθ ha hb s' hs' hs'θ hun hcurv hsub s'' s₁ hs'' hs''₁ hs₁
      ms hms m K Q α β hQ hαβ himg hcov] with k ⟨hX, hτ⟩ hlift hchain
  refine ⟨hX, fun y hy t' ht' => ?_⟩
  obtain ⟨j, p, hp, hτj, hs, hl, hdeep, hyeq⟩ := hlift hX y hy
  exact hchain _ hτ j p hp hτj hs hl hdeep y hyeq t' ht'

/-- **(B) over (B-ii) and (B-iii)**: `regularStarBoxLifting_of_children` with (B-i) proved. -/
theorem regularStarBoxLifting_of_sliceLift_chain (hBii : RegularStarBoxSliceLiftStatement.{u})
    (hBiii : RegularStarBoxChainStatement.{u}) : RegularStarBoxLiftingStatement.{u} :=
  regularStarBoxLifting_of_children regularStarBoxBase hBii hBiii

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]

/-- **B1-iii over (B-i), (B-ii), (B-iii)**: `nashRowLimitCurvatureRadiusFloor'_of_starBoxLifting`
with (B) from `regularStarBoxLifting_of_children`. -/
theorem nashRowLimitCurvatureRadiusFloor'_of_starBoxChildren
    (hBi : RegularStarBoxBaseStatement.{u}) (hBii : RegularStarBoxSliceLiftStatement.{u})
    (hBiii : RegularStarBoxChainStatement.{u}) :
    NashRowLimitCurvatureRadiusFloorStatement'.{u} E :=
  nashRowLimitCurvatureRadiusFloor'_of_starBoxLifting
    (regularStarBoxLifting_of_children hBi hBii hBiii)

/-- **B1-iii over (B-ii) and (B-iii)**: `nashRowLimitCurvatureRadiusFloor'_of_starBoxLifting`
with (B) from `regularStarBoxLifting_of_sliceLift_chain`. -/
theorem nashRowLimitCurvatureRadiusFloor'_of_sliceLift_chain
    (hBii : RegularStarBoxSliceLiftStatement.{u}) (hBiii : RegularStarBoxChainStatement.{u}) :
    NashRowLimitCurvatureRadiusFloorStatement'.{u} E :=
  nashRowLimitCurvatureRadiusFloor'_of_starBoxLifting
    (regularStarBoxLifting_of_sliceLift_chain hBii hBiii)

end RicciFlow.Bamler.Structure
