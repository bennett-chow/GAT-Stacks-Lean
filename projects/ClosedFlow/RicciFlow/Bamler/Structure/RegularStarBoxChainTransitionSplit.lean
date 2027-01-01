/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RegularStarBoxChainSplit
import RicciFlow.Bamler.MetricFlow.ConvergenceChartKernelPair

/-! # (C-trans) over a limit ladder and a stage transition

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Cl_rrm_conv_pt` (a) (l.4804–4806), citing
Bamler II (arXiv:2008.09298v2), Theorem 9.21(c) and Claim 9.21.1. The child (C-trans)
`RegularStarBoxChainTransitionStatement` (`RegularStarBoxChainSplit.lean`) is split at a
limit-level interface `RegularStarBoxLadderRobust η N D`: for `i < N`, every box parameter
`(p, τ)` in the closure of `{(p, τ) : p ∈ Q_j, τ ∈ [α_j, β_j], |τ - t(z)| ≤ T,
K_j.lim(p, τ) ∈ D i}` (`T = (s₁² + s''²)/2`) is re-expressed in a box `j₁` at the same time,
`K_j.lim(p, τ) = K_{j₁}.lim(q, τ)` with `q ∈ int Q_{j₁}`, robustly: for some `δ > 0` and a
neighbourhood `U` of `q`, every `q' ∈ U` and window time `t'` with `|t' - τ| ≤ η + δ` has
`t' ∈ [α_{j₁}, β_{j₁}]` and `K_{j₁}.lim(q', t') ∈ D (i + 1)`.

* (T-a) `RegularStarBoxTubeLadderStatement` (limit only): a Lebesgue number `η` of the box
  cover of the compact tube `L`, and for every `N` a ladder of open tubes `D` with
  `P(z; (s'' + s₁)/2) ⊆ D 0` that is robust in this sense;
* (T-b) `RegularStarBoxLadderTransitionStatement` (stage, Claim 9.21.1 over a compact parameter
  set): for any `η > 0` and any robust ladder, eventually in `k` every stage chart point over
  `D i` is a stage chart point of the robust box `j₁`, with the forward limit property; no
  stage open-times clause;
* (T-c) `ConvergenceChart.eventually_mem_openTimes_chart` (proved): eventually in `k`, every
  relatively interior limit chart time strictly between two times of `I^∞` is a relatively
  interior stage chart time.

The glue `regularStarBoxChainTransition_of_children` is (C-trans) ⇐ (T-a) + (T-b) (+ (T-c)).
(T-b) quantifies over all window times `τ` and all `η > 0`, so its `t' = τ` instance is the
fixed-time box transition that (ii-a)'s box-by-box path lift uses (with its own ladder `D`).

Main results:
* `ConvergenceChart.eventually_mem_openTimes_chart` : (T-c);
* `regularStarBoxChainTransition_of_children` : (C-trans) ⇐ (T-a) + (T-b);
* `regularStarBoxChain_of_ladderChildren` : (B-iii) ⇐ (T-a) + (T-b);
* `nashRowLimitCurvatureRadiusFloor'_of_sliceChildren_ladderChildren` :
  B1-iii ⇐ (ii-a) + (ii-b) + (T-a) + (T-b).

Not used: `NashRowStarCoverStatement'`, B / B1 / B1-ii, `Lem_tdrrm` (g), constants of
`Box216BridgeTransport`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter
open DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness RicciFlow.Geometry
open Bamler Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Topology NNReal Manifold

universe u uE
namespace RicciFlow.Bamler.Structure

/-! ## (T-c) Stage chart times -/

/-- **(T-c) Relatively interior limit chart times are eventually relatively interior stage
chart times.** For a finite family of convergence charts and `a, b ∈ I^∞`: eventually in `k`,
every `t ∈ K_j.lim.openTimes` with `a < t < b` lies in `(K_j.chart k).openTimes`. Such `t` is
interior to `K_j.lim.times` (`RegularChart.mem_interior_times_of_mem_openTimes`), and
eventually `K_j.lim.times ⊆ (K_j.chart k).times` (`eventually_embedding`). -/
theorem ConvergenceChart.eventually_mem_openTimes_chart {I : Option ℕ → Set ℝ}
    {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (P o).flow) A} {W : Set ℝ} {m : ℕ}
    (K : Fin m → ConvergenceChart P C W) (hI : (P none).times.OrdConnected) {a b : ℝ}
    (ha : a ∈ (P none).times) (hb : b ∈ (P none).times) :
    ∀ᶠ k in atTop, ∀ j, ∀ t ∈ (K j).lim.openTimes, a < t → t < b →
      t ∈ ((K j).chart k).openTimes := by
  have hev : ∀ᶠ k in atTop, ∀ j, (K j).lim.times ⊆ ((K j).chart k).times :=
    eventually_all.2 fun j => (K j).eventually_embedding.mono fun k hk => hk.1
  filter_upwards [hev] with k hk j t ht hat htb
  have hint : t ∈ interior (K j).lim.times :=
    RegularChart.mem_interior_times_of_mem_openTimes (K j).lim hI ha hb hat htb ht
  have hnhds : ((K j).chart k).times ∈ 𝓝 t :=
    mem_of_superset (mem_interior_iff_mem_nhds.1 hint) (hk j)
  exact ⟨mem_of_mem_nhds hnhds, mem_nhdsWithin_of_mem_nhds hnhds⟩

/-! ## The limit-level interface -/

/-- **A robust ladder of limit sets for the box family** (the interface between (T-a) and
(T-b)). For `i < N` and every box `j`, every parameter `(p, τ)` in the closure (in
`Carrier × ℝ`) of `{(p, τ) : p ∈ Q_j, τ ∈ [α_j, β_j], |τ - t(z)| ≤ T, K_j.lim(p, τ) ∈ D i}` has
a box `j₁` and `q ∈ int Q_{j₁}` with `K_j.lim(p, τ) = K_{j₁}.lim(q, τ)`, together with `δ > 0`
and a neighbourhood `U` of `q` such that every `q' ∈ U` and every `t'` with `|t' - τ| ≤ η + δ`
and `|t' - t(z)| ≤ T` has `t' ∈ [α_{j₁}, β_{j₁}]` and `K_{j₁}.lim(q', t') ∈ D (i + 1)`.
Definition (D). -/
def RegularStarBoxLadderRobust {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)}
    {A : Set ℝ} {C : MetricFlow.Correspondence.{u, u} (fun o => (P o).flow) A} {W : Set ℝ}
    {ms : ℕ → ℕ} {m : ℕ}
    (K : Fin m → ConvergenceChart (fun o => P (o.map ms)) (C.reindex (Option.map ms)) W)
    (Q : ∀ j, Set (K j).lim.Carrier) (α β : Fin m → ℝ) (z : (P none).flow.SpaceTime)
    (T η : ℝ) (N : ℕ) (D : ℕ → Set (P none).flow.SpaceTime) : Prop :=
  ∀ i < N, ∀ (j : Fin m) (p : (K j).lim.Carrier) (τ : ℝ),
    (p, τ) ∈ closure {x : (K j).lim.Carrier × ℝ | x.1 ∈ Q j ∧ x.2 ∈ Icc (α j) (β j) ∧
      |x.2 - z.time| ≤ T ∧
      ∃ hl : x.2 ∈ (K j).lim.times, (K j).lim.toSpaceTime (x.1, ⟨x.2, hl⟩) ∈ D i} →
    ∃ j₁, ∃ q ∈ interior (Q j₁), ∃ (hl : τ ∈ (K j).lim.times) (hl₁ : τ ∈ (K j₁).lim.times),
      (K j).lim.toSpaceTime (p, ⟨τ, hl⟩) = (K j₁).lim.toSpaceTime (q, ⟨τ, hl₁⟩) ∧
      ∃ δ : ℝ, 0 < δ ∧ ∃ U ∈ 𝓝 q, ∀ q' ∈ U, ∀ t' : ℝ, |t' - τ| ≤ η + δ → |t' - z.time| ≤ T →
        t' ∈ Icc (α j₁) (β j₁) ∧ ∃ hl' : t' ∈ (K j₁).lim.times,
          (K j₁).lim.toSpaceTime (q', ⟨t', hl'⟩) ∈ D (i + 1)

/-! ## The two open children -/

/-- **(T-a) A Lebesgue number and a robust ladder of tubes (limit only).** With the hypotheses
of (C-trans): there is `η > 0` such that for every `N` there are limit sets `D 0, D 1, …` with
`P(z; (s'' + s₁)/2) ⊆ D 0` forming a robust ladder (`RegularStarBoxLadderRobust`) with time
radius `T = (s₁² + s''²)/2`.

*Source.* Bamler III `Cl_rrm_conv_pt` (a), l.4804–4806 (the chain of boxes along a worldline);
journal Definitions 9.2, 9.6 (`parabolicBall`, `IsUnscathed`).

*Why true.* Put `r = (s'' + s₁)/2`, `ρ* = (r + s₁)/2`, `T = (s₁² + s''²)/2 < s₁²`, `r² ≤ T`.
The tube `L = {v(t) : v ∈ cl B(z, ρ*), |t - t(z)| ≤ T}` is compact (`P(z; s')` unscathed) and
lies in `P(z; s₁)`, so it is covered by the open box interiors `K_j.lim(int Q_j × (α_j, β_j))`
(`hcov`); let `3η` be a Lebesgue number of this cover in time and space (each `x ∈ L` is
`K_{j₁}.lim(q, t)` with `q ∈ int Q_{j₁}` and the window part of `[t - 3η, t + 3η]` inside
`(α_{j₁}, β_{j₁})`). Given `N`, let `D i` be the tube of the open ball `B(z, ρ_i)`,
`ρ_i = r + i(ρ* - r)/N`, over the window (so `P(z; r) ⊆ D 0`). For `(p, τ)` in the closure,
`x = K_j.lim(p, τ)` is a limit of points of `D i` (continuity of the chart), so lies on the
closed tube of radius `ρ_i` inside `L`; the box `j₁` of `x` gives `q` (chart times agree), and
`K_{j₁}.lim(q, t') = v(t')` stays on that closed tube for window times `t'` (worldlines of
the regular part, (C1)). By compactness of `{q} × [τ - 2η, τ + 2η]` and openness of
`D (i + 1)` around the closed `ρ_i`-tube, a neighbourhood `U` of `q` and `δ = η` work.

*Size.* 200–300 lines (compact tube in an unscathed parabolic ball; Lebesgue number of an open
cover in the limit spacetime; continuity of worldline tubes). -/
def RegularStarBoxTubeLadderStatement : Prop :=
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
      ∃ η : ℝ, 0 < η ∧ ∀ N : ℕ, ∃ D : ℕ → Set (P none).flow.SpaceTime,
        regularParabolicBall hS.ordConnected_times hIn hS.regularPartsCompatible' none z
          ((s'' + s₁) / 2) ⊆ D 0 ∧
        RegularStarBoxLadderRobust K Q α β z ((s₁ ^ 2 + s'' ^ 2) / 2) η N D

/-- **(T-b) The uniform stage box transition over a robust ladder** (Claim 9.21.1 over a compact
parameter set). With the hypotheses of (C-trans), for every `η > 0`, `N` and robust ladder `D`
(`RegularStarBoxLadderRobust`): for large `k`, every `i < N` and every stage chart point
`(K_j.chart k)(ψ^j_k(p), τ)` (`p ∈ Q_j`, `τ ∈ [α_j, β_j]` a relatively interior stage time,
`|τ - t(z)| ≤ T`) whose limit counterpart `K_j.lim(p, τ)` lies in `D i` equals
`(K_{j₁}.chart k)(ψ^{j₁}_k(p₁), τ)` for a box `j₁` and `p₁ ∈ Q_{j₁}`, such that every
`t' ∈ [τ - η, τ + η] ∩ I^{ms k}` with `|t' - t(z)| ≤ T` lies in `[α_{j₁}, β_{j₁}]` and has
`K_{j₁}.lim(p₁, t') ∈ D (i + 1)`.

*Source.* Bamler II (arXiv:2008.09298v2), Theorem 9.21(c) (chartwise `converges_iff`) and
Claim 9.21.1 (`TransitionsTendstoId`); Bamler III `Cl_rrm_conv_pt` (a), l.4804–4806.

*Why true.* By contradiction: otherwise, for some fixed `i < N` and `j` (finitely many) and
infinitely many `k`, a failing `(p_k, τ_k)` lies in the parameter set of `(i, j)`, inside the
compact `Q_j × [α_j, β_j]`; along a further subsequence `κ`, `(p_k, τ_k) → (p, τ)` in its
closure. Robustness gives `j₁`, `q`, `δ`, `U`. The stage points `x_k = (K_j.chart k)(ψ(p_k),
τ_k)` converge within the correspondence to `K_j.lim(p, τ) = K_{j₁}.lim(q, τ)` (`converges_iff`
of `K_j` along `κ`, `⇐`); `converges_iff` of `K_{j₁}` along `κ` (`⇒`) writes
`x_k = (K_{j₁}.chart k)(ψ(q_k), τ_k')` with `(q_k, τ_k') → (q, τ)`, and `τ_k' = τ_k` (chart
points carry their time). Eventually `q_k ∈ U ∩ Q_{j₁}` and `|τ_k - τ| < δ`, so every
`t'` with `|t' - τ_k| ≤ η` (in the window) has `|t' - τ| ≤ η + δ`: `p₁ = q_k` works,
contradicting the failure.

*Size.* 150–200 lines (subsequence extraction on a compact parameter set over finitely many
`(i, j)`; two uses of `converges_iff` along `κ`; time of a chart point). -/
def RegularStarBoxLadderTransitionStatement : Prop :=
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
      ∀ η : ℝ, 0 < η → ∀ (N : ℕ) (D : ℕ → Set (P none).flow.SpaceTime),
        RegularStarBoxLadderRobust K Q α β z ((s₁ ^ 2 + s'' ^ 2) / 2) η N D →
        ∀ᶠ k in atTop, ∀ i < N, ∀ τ : ℝ, |τ - z.time| ≤ (s₁ ^ 2 + s'' ^ 2) / 2 →
          ∀ j, ∀ p ∈ Q j, τ ∈ Icc (α j) (β j) →
          ∀ (hs : τ ∈ ((K j).chart k).openTimes) (hl : τ ∈ (K j).lim.times),
            (K j).lim.toSpaceTime (p, ⟨τ, hl⟩) ∈ D i →
          ∃ j₁, ∃ p₁ ∈ Q j₁, ∃ hs₁ : τ ∈ ((K j₁).chart k).times,
            ((K j).chart k).toSpaceTime ((K j).toCarrier k p, ⟨τ, hs.1⟩) =
                ((K j₁).chart k).toSpaceTime ((K j₁).toCarrier k p₁, ⟨τ, hs₁⟩) ∧
              ∀ t' ∈ Icc (τ - η) (τ + η) ∩ (P (some (ms k))).times,
                |t' - z.time| ≤ (s₁ ^ 2 + s'' ^ 2) / 2 →
                t' ∈ Icc (α j₁) (β j₁) ∧ ∃ hl' : t' ∈ (K j₁).lim.times,
                  (K j₁).lim.toSpaceTime (p₁, ⟨t', hl'⟩) ∈ D (i + 1)

/-! ## The glue -/

/-- **(C-trans) ⇐ (T-a) + (T-b).** Take `η` and, for each `N`, the robust ladder `D` from (T-a);
(T-b) gives the stage transition into a box `j₁` with the forward limit property. The window
`|t' - t(z)| ≤ T < θ²` lies strictly between two times `a < b` of `I^∞`, and `t'`, `τ` are in
`[α_{j₁}, β_{j₁}] ⊆ K_{j₁}.lim.openTimes`, so (T-c) makes them relatively interior stage
times. -/
theorem regularStarBoxChainTransition_of_children
    (hlad : RegularStarBoxTubeLadderStatement.{u})
    (htr : RegularStarBoxLadderTransitionStatement.{u}) :
    RegularStarBoxChainTransitionStatement.{u} := by
  intro I P A C W H hS hIn z θ hθ ha hb s' hs' hs'θ hun hcurv hsub s'' s₁ hs'' hs''₁ hs₁
    ms hms m K Q α β hQ hαβ himg hcov
  obtain ⟨η, hη, hD⟩ := hlad P C W H hS hIn z θ hθ ha hb s' hs' hs'θ hun hcurv hsub s'' s₁ hs''
    hs''₁ hs₁ ms hms m K Q α β hQ hαβ himg hcov
  refine ⟨η, hη, fun N => ?_⟩
  obtain ⟨D, hD0, hrob⟩ := hD N
  refine ⟨D, hD0, ?_⟩
  have hev := htr P C W H hS hIn z θ hθ ha hb s' hs' hs'θ hun hcurv hsub s'' s₁ hs'' hs''₁ hs₁
    ms hms m K Q α β hQ hαβ himg hcov η hη N D hrob
  obtain ⟨a, haI, hat⟩ := ha
  obtain ⟨b, hbI, hbt⟩ := hb
  have hs₁θ : s₁ < θ := hs₁.trans hs'θ
  have h1 : s₁ * s₁ < θ * θ := mul_self_lt_mul_self (by linarith) hs₁θ
  have h2 : s'' * s'' < s₁ * s₁ := mul_self_lt_mul_self hs''.le hs''₁
  have hT : (s₁ ^ 2 + s'' ^ 2) / 2 < θ ^ 2 := by rw [sq, sq, sq]; linarith
  have hwin : ∀ t' : ℝ, |t' - z.time| ≤ (s₁ ^ 2 + s'' ^ 2) / 2 → a < t' ∧ t' < b := by
    intro t' ht'
    obtain ⟨h1, h2⟩ := abs_le.1 ht'
    constructor <;> linarith
  filter_upwards [hev, ConvergenceChart.eventually_mem_openTimes_chart K
    (hS.ordConnected_times none) haI hbI] with k hk hopen
  intro i hi τ hτ j p hp hτj hs hl hDi
  obtain ⟨j₁, p₁, hp₁, hs₁', heq, hfwd⟩ := hk i hi τ hτ j p hp hτj hs hl hDi
  have hτI : τ ∈ (P (some (ms k))).times := ((K j).chart k).times_subset hs.1
  have hτ₁ := (hfwd τ ⟨⟨by linarith, by linarith⟩, hτI⟩ hτ).1
  refine ⟨j₁, p₁, hp₁, hopen j₁ τ (hαβ j₁ hτ₁) (hwin τ hτ).1 (hwin τ hτ).2, heq, ?_⟩
  intro t' ht' ht'z
  obtain ⟨ht'j, hl', hD'⟩ := hfwd t' ht' ht'z
  exact ⟨ht'j, hopen j₁ t' (hαβ j₁ ht'j) (hwin t' ht'z).1 (hwin t' ht'z).2, hl', hD'⟩

/-- **(B-iii) ⇐ (T-a) + (T-b)**: `regularStarBoxChain_of_transition` over
`regularStarBoxChainTransition_of_children`. -/
theorem regularStarBoxChain_of_ladderChildren (hlad : RegularStarBoxTubeLadderStatement.{u})
    (htr : RegularStarBoxLadderTransitionStatement.{u}) : RegularStarBoxChainStatement.{u} :=
  regularStarBoxChain_of_transition (regularStarBoxChainTransition_of_children hlad htr)

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]

/-- **B1-iii over (ii-a), (ii-b), (T-a), (T-b)**:
`nashRowLimitCurvatureRadiusFloor'_of_sliceChildren_chainTransition` with (C-trans) from
`regularStarBoxChainTransition_of_children`. -/
theorem nashRowLimitCurvatureRadiusFloor'_of_sliceChildren_ladderChildren
    (hA : RegularStarBoxSliceLiftNearStatement.{u})
    (hB : RegularParabolicBallSliceDepthStatement.{u})
    (hlad : RegularStarBoxTubeLadderStatement.{u})
    (htr : RegularStarBoxLadderTransitionStatement.{u}) :
    NashRowLimitCurvatureRadiusFloorStatement'.{u} E :=
  nashRowLimitCurvatureRadiusFloor'_of_sliceChildren_chainTransition hA hB
    (regularStarBoxChainTransition_of_children hlad htr)

end RicciFlow.Bamler.Structure
