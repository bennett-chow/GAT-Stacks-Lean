/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RegularStarBoxSliceLiftSplit
import RicciFlow.Bamler.MetricFlow.ParabolicLimitExtensionStage

/-! # (B-iii) worldline chaining over one uniform box transition

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Cl_rrm_conv_pt` (a) (l.4804–4806), citing
Bamler II (arXiv:2008.09298v2), Theorem 9.21(c) and Claim 9.21.1. The child (B-iii)
`RegularStarBoxChainStatement` (`RegularStarBoxLiftingSplit.lean`) of
`regularStarBoxLifting_of_sliceLift_chain` is reduced in two proved layers to one child:

* (C-trans) `RegularStarBoxChainTransitionStatement` (no survival; transition and Lebesgue
  number): a uniform time step `η > 0`, and for every number `N` of steps a ladder
  `D 0, D 1, …` of limit sets with `P(z; (s'' + s₁)/2) ⊆ D 0`, such that for large `k` a stage
  chart point of a box `j` whose limit counterpart lies in `D i` (at a time `τ` within
  `(s₁² + s''²)/2` of `t(z)`) is also the stage chart point `(K_{j₁}.chart k)(ψ^{j₁}_k(p₁), τ)`
  of a box `j₁` whose chart line keeps relatively interior stage times, box times and limit
  counterparts in `D (i + 1)` at every stage time `t'` within `η` of `τ` (and in the window).

The layers:
* (C1) `regularChart_exists_survivesTo_regularPart` (proved): a regular-chart line
  `t ↦ φ(q, t)` over relatively interior chart times is a worldline of the regular part;
* (C2) `RegularStarBoxChainStepStatement`, the uniform `η`-step with survival, proved from
  (C-trans) and (C1) in `regularStarBoxChainStep_of_transition`;
* (C3) the induction along the chain, `regularStarBoxChain_of_step`: with
  `N = ⌈s''² / η⌉₊`, the times `t_i = τ + (i / N)(t' - τ)` are `η`-spaced, stay in the window
  and in `I^{ms k}`, and survival composes (`SurvivesTo.trans`).

(C-trans) is the uniform box transition (Claim 9.21.1 over a compact limit set, with a Lebesgue
number of the box cover) that (ii-a)'s box-by-box path lift also uses, at a fixed time.

Main results:
* `regularChart_exists_survivesTo_regularPart` : (C1);
* `regularStarBoxChainStep_of_transition` : (C2) ⇐ (C-trans);
* `regularStarBoxChain_of_step` : (B-iii) ⇐ (C2);
* `regularStarBoxChain_of_transition` : (B-iii) ⇐ (C-trans);
* `regularStarBoxLifting_of_sliceChildren_chainTransition` : (B) ⇐ (ii-a) + (ii-b) + (C-trans);
* `nashRowLimitCurvatureRadiusFloor'_of_sliceChildren_chainTransition` :
  B1-iii ⇐ (ii-a) + (ii-b) + (C-trans).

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

/-! ## (C1) One box: regular-chart lines are worldlines of the regular part -/

/-- **(C1) A regular-chart line is a worldline of the regular part.** For a regular chart `φ` of
a metric flow and relatively interior chart times `τ, t'`, the regular point `y = φ(q, τ)`
survives in `ℛ` to `t'` with `y(t') = φ(q, t')`: `φ` restricted to its relatively interior
times is an atlas chart of `ℛ` (`RegularChart.toRegularPartChart`), and chart lines of atlas
charts are worldlines (`survivesTo_chart_of_mem_times`). -/
theorem regularChart_exists_survivesTo_regularPart {I : Set ℝ} {F : MetricFlow.{u} I}
    {hI : I.OrdConnected} {hIn : I.Nontrivial}
    {hcompat : ∀ φ ψ : F.RegularChart, φ.toRegularPartChart.Compatible ψ.toRegularPartChart}
    (φ : F.RegularChart) (q : φ.Carrier) {τ t' : ℝ} (hτ : τ ∈ φ.openTimes)
    (ht' : t' ∈ φ.openTimes) (y : F.regularPart)
    (hy : (y : F.SpaceTime) = φ.toSpaceTime (q, ⟨τ, hτ.1⟩)) :
    ∃ w : F.regularPart, (F.regularPartSpacetime hI hIn hcompat).SurvivesTo y t' w ∧
      (w : F.SpaceTime) = φ.toSpaceTime (q, ⟨t', ht'.1⟩) := by
  have hy' : y = φ.toRegularPartChart (q, ⟨τ, hτ⟩) := Subtype.ext hy
  subst hy'
  exact ⟨φ.toRegularPartChart (q, ⟨t', ht'⟩),
    RicciFlowSpacetime.survivesTo_chart_of_mem_times
      (𝓢 := F.regularPartSpacetime hI hIn hcompat) ⟨φ, rfl⟩ q hτ ht', rfl⟩

/-! ## The child (C-trans) -/

/-- **(C-trans) One uniform box transition along a ladder of limit sets.** With the hypotheses
of (B-iii): there is `η > 0` such that for every `N` there are limit sets `D 0, D 1, …` with
`P(z; (s'' + s₁)/2) ⊆ D 0` and, for large `k` and every `i < N`: a stage chart point
`(K_j.chart k)(ψ^j_k(p), τ)` (`p ∈ Q_j`, `τ ∈ [α_j, β_j]` a relatively interior stage time,
`|τ - t(z)| ≤ (s₁² + s''²)/2`) whose limit counterpart `K_j.lim(p, τ)` lies in `D i` equals
`(K_{j₁}.chart k)(ψ^{j₁}_k(p₁), τ)` for a box `j₁`, `p₁ ∈ Q_{j₁}`, `τ` a relatively interior
stage time of `j₁`, such that every `t' ∈ [τ - η, τ + η] ∩ I^{ms k}` with
`|t' - t(z)| ≤ (s₁² + s''²)/2` lies in `[α_{j₁}, β_{j₁}]`, is a relatively interior stage time of
`j₁`, and has `K_{j₁}.lim(p₁, t') ∈ D (i + 1)`. No survival is involved.

*Source.* Bamler III `Cl_rrm_conv_pt` (a), l.4804–4806; Bamler II (arXiv:2008.09298v2)
Theorem 9.21(c) (chartwise `converges_iff`, `metric_tendsto`) and Claim 9.21.1
(`TransitionsTendstoId`).

*Why true.* Put `r = (s'' + s₁)/2`, `ρ* = (r + s₁)/2`, `T = (s₁² + s''²)/2 < s₁²` (and
`r² ≤ T`). The tube `L = {v(t) : v ∈ cl B(z, ρ*), |t - t(z)| ≤ T}` is compact (unscathed
`P(z; s')`) and lies in `P(z; s₁)`, so it is covered by the open box interiors
`K_j.lim(int Q_j × (α_j, β_j))`; let `η` be a Lebesgue number of this cover in time and space
(every `x ∈ L` is `K_{j₁}.lim(p₁, t)` with `p₁` deep in `Q_{j₁}` and `[t - η, t + η]` (within
the window) in `(α_{j₁}, β_{j₁})`). Given `N`, let `D i` be the open tube of radius
`ρ_i = r + i (ρ* - r)/N` and time radius `T` (`D 0 ⊇ P(z; r)` since `r² ≤ T`). For a stage
point over `x = v(τ) ∈ D i`: the transition of Claim 9.21.1 (uniform over the compact
`cl D i`, finitely many box pairs) re-expresses it in the box `j₁` of `x` with `p₁'` within
`o(1)` of `p₁`, so `p₁' ∈ Q_{j₁}`; the stage chart times contain `lim.times ⊇ [α_{j₁}, β_{j₁}]`
for large `k` (`eventually_embedding`) and are relatively open there (these times are interior
to `I^∞`). `K_{j₁}.lim(p₁', t')` is within `o(1)` of `K_{j₁}.lim(p₁, t') = v(t') ∈ D i`, hence in
`D (i + 1)` for large `k`, uniformly; finitely many `i < N`.

*Size.* 150–250 lines (to be split: uniform transition over a compact limit set, shared with
(ii-a)'s box transition; Lebesgue number of the box cover of the tube `L`; the ladder). -/
def RegularStarBoxChainTransitionStatement : Prop :=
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
        ∀ᶠ k in atTop, ∀ i < N, ∀ τ : ℝ, |τ - z.time| ≤ (s₁ ^ 2 + s'' ^ 2) / 2 →
          ∀ j, ∀ p ∈ Q j, τ ∈ Icc (α j) (β j) →
          ∀ (hs : τ ∈ ((K j).chart k).openTimes) (hl : τ ∈ (K j).lim.times),
            (K j).lim.toSpaceTime (p, ⟨τ, hl⟩) ∈ D i →
          ∃ j₁, ∃ p₁ ∈ Q j₁, ∃ hs₁ : τ ∈ ((K j₁).chart k).openTimes,
            ((K j).chart k).toSpaceTime ((K j).toCarrier k p, ⟨τ, hs.1⟩) =
                ((K j₁).chart k).toSpaceTime ((K j₁).toCarrier k p₁, ⟨τ, hs₁.1⟩) ∧
              ∀ t' ∈ Icc (τ - η) (τ + η) ∩ (P (some (ms k))).times,
                |t' - z.time| ≤ (s₁ ^ 2 + s'' ^ 2) / 2 →
                t' ∈ Icc (α j₁) (β j₁) ∧ t' ∈ ((K j₁).chart k).openTimes ∧
                  ∃ hl' : t' ∈ (K j₁).lim.times,
                    (K j₁).lim.toSpaceTime (p₁, ⟨t', hl'⟩) ∈ D (i + 1)

/-! ## (C2) The uniform step with survival -/

/-- **(C2) One uniform time step along a ladder of limit sets.** With the hypotheses of
(B-iii): there is `η > 0` such that for every `N` there are limit sets `D 0, D 1, …` with
`P(z; (s'' + s₁)/2) ⊆ D 0` and, for large `k` and every `i < N`: a stage chart point
`y = (K_j.chart k)(ψ^j_k(p), τ)` (`p ∈ Q_j`, `τ ∈ [α_j, β_j]` a relatively interior stage time,
`|τ - t(z)| ≤ (s₁² + s''²)/2`) whose limit counterpart `K_j.lim(p, τ)` lies in `D i` survives to
every `t' ∈ [τ - η, τ + η] ∩ I^{ms k}` with `|t' - t(z)| ≤ (s₁² + s''²)/2`, and
`y(t') = (K_{j'}.chart k)(ψ^{j'}_k(p'), t')` with `p' ∈ Q_{j'}`, `t' ∈ [α_{j'}, β_{j'}]` a
relatively interior stage time and `K_{j'}.lim(p', t') ∈ D (i + 1)`. Proved from (C-trans) and
(C1) in `regularStarBoxChainStep_of_transition`. -/
def RegularStarBoxChainStepStatement : Prop :=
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
        ∀ᶠ k in atTop, ∀ i < N, ∀ τ : ℝ, |τ - z.time| ≤ (s₁ ^ 2 + s'' ^ 2) / 2 →
          ∀ j, ∀ p ∈ Q j, τ ∈ Icc (α j) (β j) →
          ∀ (hs : τ ∈ ((K j).chart k).openTimes) (hl : τ ∈ (K j).lim.times),
            (K j).lim.toSpaceTime (p, ⟨τ, hl⟩) ∈ D i →
          ∀ y : (P (some (ms k))).flow.regularPart,
            (y : (P (some (ms k))).flow.SpaceTime) =
              ((K j).chart k).toSpaceTime ((K j).toCarrier k p, ⟨τ, hs.1⟩) →
          ∀ t' ∈ Icc (τ - η) (τ + η) ∩ (P (some (ms k))).times,
            |t' - z.time| ≤ (s₁ ^ 2 + s'' ^ 2) / 2 →
            ∃ j', ∃ p' ∈ Q j', t' ∈ Icc (α j') (β j') ∧
              ∃ hs' : t' ∈ ((K j').chart k).openTimes, ∃ hl' : t' ∈ (K j').lim.times,
                (K j').lim.toSpaceTime (p', ⟨t', hl'⟩) ∈ D (i + 1) ∧
                ∃ w, (regularSpacetime hS.ordConnected_times hIn hS.regularPartsCompatible'
                    (some (ms k))).SurvivesTo y t' w ∧
                  (w : (P (some (ms k))).flow.SpaceTime) =
                    ((K j').chart k).toSpaceTime ((K j').toCarrier k p', ⟨t', hs'.1⟩)

/-- **(C2) ⇐ (C-trans).** (C-trans) re-expresses the stage point `y` in a box `j₁` whose chart
line keeps relatively interior stage times up to `t'`; (C1) on the stage chart `K_{j₁}.chart k`
makes that line the worldline of `y` in `ℛ^{ms k}`. -/
theorem regularStarBoxChainStep_of_transition
    (htr : RegularStarBoxChainTransitionStatement.{u}) : RegularStarBoxChainStepStatement.{u} := by
  intro I P A C W H hS hIn z θ hθ ha hb s' hs' hs'θ hun hcurv hsub s'' s₁ hs'' hs''₁ hs₁
    ms hms m K Q α β hQ hαβ himg hcov
  obtain ⟨η, hη, hD⟩ := htr P C W H hS hIn z θ hθ ha hb s' hs' hs'θ hun hcurv hsub s'' s₁ hs''
    hs''₁ hs₁ ms hms m K Q α β hQ hαβ himg hcov
  refine ⟨η, hη, fun N => ?_⟩
  obtain ⟨D, hD0, hDev⟩ := hD N
  refine ⟨D, hD0, ?_⟩
  filter_upwards [hDev] with k hk
  intro i hi τ hτ j p hp hτj hs hl hDi y hyeq t' ht' ht'z
  obtain ⟨j₁, p₁, hp₁, hs₁, heq, hfwd⟩ := hk i hi τ hτ j p hp hτj hs hl hDi
  obtain ⟨hαβ₁, hs', hl', hD'⟩ := hfwd t' ht' ht'z
  obtain ⟨w, hw, hweq⟩ := regularChart_exists_survivesTo_regularPart ((K j₁).chart k)
    ((K j₁).toCarrier k p₁) hs₁ hs' y (hyeq.trans heq)
  exact ⟨j₁, p₁, hp₁, hαβ₁, hs', hl', hD', w, hw, hweq⟩

/-! ## (C3) The induction along the chain -/


/-- **(C3) (B-iii) ⇐ (C2).** Take `η` from (C2), `N = ⌈s''² / η⌉₊ ≥ 1` and the ladder `D` for
this `N`. For large `k`, given `τ`, the stage point `y` and `t' ∈ [τ - s''², τ + s''²] ∩ I^{ms k}`,
the times `t_i = τ + (i / N)(t' - τ)`, `i ≤ N`, satisfy `|t_{i+1} - t_i| ≤ s''² / N ≤ η`,
`|t_i - t(z)| ≤ (s₁² - s''²)/2 + s''² = (s₁² + s''²)/2` and `t_i ∈ [τ, t'] ⊆ I^{ms k}`. By
induction on `i`, `y` survives to `t_i` landing on a stage chart point whose limit counterpart
lies in `D i` (base: `y` itself, `P(z; (s'' + s₁)/2) ⊆ D 0`; step: (C2) and
`SurvivesTo.trans`); at `i = N`, `t_N = t'`. -/
theorem regularStarBoxChain_of_step (hstep : RegularStarBoxChainStepStatement.{u}) :
    RegularStarBoxChainStatement.{u} := by
  intro I P A C W H hS hIn z θ hθ ha hb s' hs' hs'θ hun hcurv hsub s'' s₁ hs'' hs''₁ hs₁
    ms hms m K Q α β hQ hαβ himg hcov
  obtain ⟨η, hη, hD⟩ := hstep P C W H hS hIn z θ hθ ha hb s' hs' hs'θ hun hcurv hsub s'' s₁ hs''
    hs''₁ hs₁ ms hms m K Q α β hQ hαβ himg hcov
  set N : ℕ := ⌈s'' ^ 2 / η⌉₊ with hNdef
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.ceil_pos.2 (by positivity))
  have hNη : s'' ^ 2 ≤ N * η := by
    have h := Nat.le_ceil (s'' ^ 2 / η)
    rw [div_le_iff₀ hη] at h
    exact h
  obtain ⟨D, hD0, hDev⟩ := hD N
  filter_upwards [hDev] with k hk
  intro τ hτ j p hp hτj hs hl hdeep y hyeq t' ht'
  set R := regularSpacetime hS.ordConnected_times hIn hS.regularPartsCompatible' (some (ms k))
  obtain ⟨tt, htt⟩ : ∃ tt : ℕ → ℝ, ∀ i, tt i = τ + (i : ℝ) / N * (t' - τ) := ⟨_, fun _ => rfl⟩
  obtain ⟨⟨ht'1, ht'2⟩, ht'I⟩ := ht'
  obtain ⟨hτ1, hτ2⟩ := abs_le.1 hτ
  have hτI : τ ∈ (P (some (ms k))).times := ((K j).chart k).times_subset hs.1
  -- `λ_i = i / N ∈ [0, 1]` for `i ≤ N`
  have hlam : ∀ i ≤ N, 0 ≤ (i : ℝ) / N ∧ (i : ℝ) / N ≤ 1 := fun i hi =>
    ⟨by positivity, (div_le_one hN).2 (by exact_mod_cast hi)⟩
  have hwin : ∀ i ≤ N, |tt i - z.time| ≤ (s₁ ^ 2 + s'' ^ 2) / 2 := by
    intro i hi
    obtain ⟨h0, h1⟩ := hlam i hi
    rw [htt, abs_le]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left ht'1 h0, mul_le_mul_of_nonneg_left ht'2 h0]
  have htimes : ∀ i ≤ N, tt i ∈ (P (some (ms k))).times := by
    intro i hi
    obtain ⟨h0, h1⟩ := hlam i hi
    refine (hS.ordConnected_times (some (ms k))).uIcc_subset hτI ht'I ?_
    rw [htt]
    rcases le_total τ t' with h | h
    · rw [uIcc_of_le h]
      constructor <;> nlinarith
    · rw [uIcc_of_ge h]
      constructor <;> nlinarith
  have hgap : ∀ i, tt (i + 1) ∈ Icc (tt i - η) (tt i + η) := by
    intro i
    have hd : tt (i + 1) - tt i = (t' - τ) / N := by
      rw [htt, htt]
      push_cast
      field_simp
      ring
    have hb : |(t' - τ) / N| ≤ η := by
      rw [abs_div, abs_of_pos hN, div_le_iff₀ hN]
      have : |t' - τ| ≤ s'' ^ 2 := abs_le.2 ⟨by linarith, by linarith⟩
      linarith
    obtain ⟨hb1, hb2⟩ := abs_le.1 hb
    constructor <;> linarith
  have hclaim : ∀ i ≤ N, ∃ j', ∃ p' ∈ Q j', tt i ∈ Icc (α j') (β j') ∧
      ∃ hs' : tt i ∈ ((K j').chart k).openTimes, ∃ hl' : tt i ∈ (K j').lim.times,
        (K j').lim.toSpaceTime (p', ⟨tt i, hl'⟩) ∈ D i ∧
        ∃ w, R.SurvivesTo y (tt i) w ∧
          (w : (P (some (ms k))).flow.SpaceTime) =
            ((K j').chart k).toSpaceTime ((K j').toCarrier k p', ⟨tt i, hs'.1⟩) := by
    intro i hi
    induction i with
    | zero =>
      have h0 : tt 0 = τ := by rw [htt]; simp
      rw [h0]
      have hty : R.time y = τ := by
        rw [regularPartSpacetime_time, hyeq]
        rfl
      exact ⟨j, p, hp, hτj, hs, hl, hD0 hdeep, y, hty ▸ R.survivesTo_self y, hyeq⟩
    | succ i ih =>
      obtain ⟨j₁, p₁, hp₁, hτ₁, hs₁', hl₁, hD₁, w₁, hw₁, hw₁eq⟩ := ih (Nat.le_of_succ_le hi)
      obtain ⟨j₂, p₂, hp₂, hτ₂, hs₂, hl₂, hD₂, w₂, hw₂, hw₂eq⟩ :=
        hk i (Nat.lt_of_succ_le hi) (tt i) (hwin i (Nat.le_of_succ_le hi)) j₁ p₁ hp₁ hτ₁ hs₁'
          hl₁ hD₁ w₁ hw₁eq (tt (i + 1)) ⟨hgap i, htimes (i + 1) hi⟩ (hwin (i + 1) hi)
      exact ⟨j₂, p₂, hp₂, hτ₂, hs₂, hl₂, hD₂, w₂, hw₁.trans hw₂, hw₂eq⟩
  have hNt : tt N = t' := by
    rw [htt, div_self hN.ne']
    ring
  obtain ⟨j', p', hp', hτ', hs', -, -, w, hw, hweq⟩ := hclaim N le_rfl
  rw [← hNt]
  exact ⟨j', p', hp', hτ', hs', w, hw, hweq⟩

/-- **(B-iii) ⇐ (C-trans)**: `regularStarBoxChain_of_step` over
`regularStarBoxChainStep_of_transition`. -/
theorem regularStarBoxChain_of_transition (htr : RegularStarBoxChainTransitionStatement.{u}) :
    RegularStarBoxChainStatement.{u} :=
  regularStarBoxChain_of_step (regularStarBoxChainStep_of_transition htr)

/-- **(B) over (ii-a), (ii-b), (C-trans)**: `regularStarBoxLifting_of_sliceChildren_chain` with
(B-iii) from `regularStarBoxChain_of_transition`. -/
theorem regularStarBoxLifting_of_sliceChildren_chainTransition
    (hA : RegularStarBoxSliceLiftNearStatement.{u})
    (hB : RegularParabolicBallSliceDepthStatement.{u})
    (htr : RegularStarBoxChainTransitionStatement.{u}) : RegularStarBoxLiftingStatement.{u} :=
  regularStarBoxLifting_of_sliceChildren_chain hA hB (regularStarBoxChain_of_transition htr)

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]

/-- **B1-iii over (ii-a), (ii-b), (C-trans)**:
`nashRowLimitCurvatureRadiusFloor'_of_sliceChildren_chain` with (B-iii) from
`regularStarBoxChain_of_transition`. -/
theorem nashRowLimitCurvatureRadiusFloor'_of_sliceChildren_chainTransition
    (hA : RegularStarBoxSliceLiftNearStatement.{u})
    (hB : RegularParabolicBallSliceDepthStatement.{u})
    (htr : RegularStarBoxChainTransitionStatement.{u}) :
    NashRowLimitCurvatureRadiusFloorStatement'.{u} E :=
  nashRowLimitCurvatureRadiusFloor'_of_sliceChildren_chain hA hB
    (regularStarBoxChain_of_transition htr)

end RicciFlow.Bamler.Structure
