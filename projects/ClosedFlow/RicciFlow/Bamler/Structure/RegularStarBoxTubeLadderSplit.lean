/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RegularStarBoxChainTransitionSplit

/-! # (T-a) over a Lebesgue number, closure capture and forward robustness

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Cl_rrm_conv_pt` (a) (l.4804–4806); journal
Definitions 9.2, 9.6 (`sliceBall`, `parabolicBall`, `IsUnscathed`). The child (T-a)
`RegularStarBoxTubeLadderStatement` (`RegularStarBoxChainTransitionSplit.lean`) is closed with the
ladder of parabolic balls `D i = P(z; ρ_i)`,
`ρ_i = ρ_hi - (ρ_hi - ρ_lo) 2⁻ⁱ`, `ρ_lo = (s'' + 3 s₁)/4`, `ρ_hi = (s'' + 7 s₁)/8`, so that
`r = (s'' + s₁)/2 ≤ ρ_lo ≤ ρ_i < ρ_{i+1} < ρ_hi < s₁` and `T = (s₁² + s''²)/2 ≤ ρ_lo²`
(`ρ_lo² - T = (s₁ - s'')(s₁ + 7 s'')/16`), over three named children:

* (L-1) `RegularStarBoxLebesgueStatement`: for `ρ < s₁` a uniform time margin `η > 0` of the box
  cover over `P(z; ρ) ∩ {|t - t(z)| ≤ T}`;
* (L-2) `RegularStarBoxClosureCaptureStatement`: closure points of the chart parameters over
  `P(z; ρ)` map into `P(z; ρ')` for `ρ < ρ' ≤ s₁`;
* (L-3) `RegularStarBoxForwardRobustStatement`: a box chart line through a point of `P(z; ρ)`
  (`T ≤ ρ²`) stays, over its window times and for nearby parameters, in `P(z; ρ')`.

Main results:
* `regularParabolicBall_mono_of_nonneg` : `P(x; r') ⊆ P(x; r)` for `0 ≤ r' ≤ r`;
* `regularStarBoxTubeLadder_of_children` : (T-a) ⇐ (L-1) + (L-2) + (L-3);
* `regularStarBoxChainTransition_of_tubeChildren` : (C-trans) ⇐ (L-1) + (L-2) + (L-3) + (T-b).

Pointers for the children: `exists_isCompact_isOpen_parabolicBall`
(`RegularParabolicBallCompactNbhdProof.lean`, compact `L` with `P(x; s₁) ⊆ L ⊆ O ⊆ P(x; s')`),
`continuousOn_survivalPoint_prod` (`Spacetime/FlowBox.lean`), `closure_sliceBall_subset`.

The glue `regularStarBoxTubeLadder_of_children` takes `η` of (L-1) at `ρ_hi` and returns `η/2`
with `δ = η/2`: at a closure point `(p, τ)` of level `i`, (L-2) puts `x = K_j.lim(p, τ)` in
`P(z; μ)`, `μ = (ρ_i + ρ_{i+1})/2`, (L-1) gives the box `j₁`, and (L-3) from `P(z; μ)` into
`P(z; ρ_{i+1})` gives `U`.

Not used: `NashRowStarCoverStatement'`, B / B1 / B1-ii, `Lem_tdrrm` (g), constants of
`Box216BridgeTransport`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter
open DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness RicciFlow.Geometry
open Bamler Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Topology NNReal Manifold

universe u
namespace RicciFlow.Bamler.Structure

/-- **Regular parabolic balls grow with the radius** (nonnegative radii). -/
theorem regularParabolicBall_mono_of_nonneg {I : Option ℕ → Set ℝ}
    {P : ∀ o, MetricFlowPair.{u} (I o)} (hI : ∀ o, (P o).times.OrdConnected)
    (hIn : ∀ o, (P o).times.Nontrivial) (hcompat : RegularPartsCompatible P) (o : Option ℕ)
    (x : (P o).flow.SpaceTime) {r r' : ℝ} (h0 : 0 ≤ r') (hle : r' ≤ r) :
    regularParabolicBall hI hIn hcompat o x r' ⊆ regularParabolicBall hI hIn hcompat o x r := by
  unfold regularParabolicBall
  split_ifs with hx
  · refine image_mono fun w hw => ?_
    obtain ⟨v, hv, t', ht', hs⟩ := (regularSpacetime hI hIn hcompat o).mem_parabolicNbhd.1 hw
    have hsq : r' ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ h0 hle 2
    exact (regularSpacetime hI hIn hcompat o).mem_parabolicNbhd.2
      ⟨v, ⟨hv.1, lt_of_lt_of_le hv.2 (ENNReal.ofReal_le_ofReal hle)⟩, t',
        ⟨by linarith [ht'.1], by linarith [ht'.2]⟩, hs⟩
  · exact subset_rfl

/-! ## The three children -/

/-- **(L-1) A uniform time margin of the box cover over a smaller parabolic ball.** With the
hypotheses of (T-a): for `ρ < s₁` there is `η > 0` such that every `x ∈ P(z; ρ)` with
`|t(x) - t(z)| ≤ T = (s₁² + s''²)/2` is `K_{j₁}.lim(q, t(x))` for a box `j₁` and
`q ∈ int Q_{j₁}`, and every window time `t'` with `|t' - t(x)| ≤ η` lies in `[α_{j₁}, β_{j₁}]`.

*Source.* Bamler III `Cl_rrm_conv_pt` (a), l.4804–4806 (the boxes cover a compact tube).

*Why true.* The window `[t(z) - T, t(z) + T]` lies in `[a, b] ⊆ I^∞` (`T < s₁² < θ²`). The tube
`L = {y(t) : y ∈ cl B(z, max ρ 0), |t - t(z)| ≤ T}` is compact (`cl B(z, s')` is compact as
`P(z; s')` is unscathed; `(y, t) ↦ y(t)` is continuous, `continuousOn_survivalPoint_prod`),
contains `P(z; ρ) ∩ {|t - t(z)| ≤ T}`, and lies in `P(z; s₁)` (`cl B(z, ρ) ⊆ B(z, s₁)`,
`T < s₁²`). The sets `V_j^ε = K_j.lim(int Q_j × ((α_j + ε, β_j - ε) ∩ I'_j))` are open (open
embedding), increase as `ε ↓ 0`, and cover `L` by `hcov`; a finite subcover gives one `ε`, and
`η = ε` works (the chart time of `x` is `t(x)`).

*Size.* 120–180 lines (compact tube; increasing open cover; finite subcover). -/
def RegularStarBoxLebesgueStatement : Prop :=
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
      ∀ ρ : ℝ, ρ < s₁ → ∃ η : ℝ, 0 < η ∧
        ∀ x ∈ regularParabolicBall hS.ordConnected_times hIn hS.regularPartsCompatible' none z ρ,
          |(x.time : ℝ) - z.time| ≤ (s₁ ^ 2 + s'' ^ 2) / 2 →
          ∃ j₁, ∃ q ∈ interior (Q j₁), ∃ hs : (x.time : ℝ) ∈ (K j₁).lim.times,
            (K j₁).lim.toSpaceTime (q, ⟨x.time, hs⟩) = x ∧
            ∀ t' : ℝ, |t' - x.time| ≤ η → |t' - z.time| ≤ (s₁ ^ 2 + s'' ^ 2) / 2 →
              t' ∈ Icc (α j₁) (β j₁)

/-- **(L-2) Closure points of the chart parameters over `P(z; ρ)` land in `P(z; ρ')`.** With the
hypotheses of (T-a): for `ρ < ρ' ≤ s₁`, every box `j` and every `(p, τ)` with `τ ∈ I'_j` in the
closure (in `Carrier × ℝ`) of `{(p, τ) : K_j.lim(p, τ) ∈ P(z; ρ)}` has
`K_j.lim(p, τ) ∈ P(z; ρ')`.

*Source.* Journal Definitions 9.2, 9.6; Bamler III `Cl_rrm_conv_pt` (a), l.4804–4806.

*Why true.* `K_j.lim` is continuous on `Carrier × I'_j`, so `K_j.lim(p, τ)` lies in the closure
of `P(z; ρ)` and in `ℛ^∞` (a chart point). The window `[t(z) - ρ², t(z) + ρ²]` lies in
`[a, b] ⊆ I^∞`, so `P(z; ρ)` lies in `{y(t) : y ∈ cl B(z, ρ), |t - t(z)| ≤ ρ²}`, the continuous
image of a compact set (`P(z; s')` unscathed), hence closed in the Hausdorff `ℛ^∞`; it lies in
`P(z; ρ')` since `cl B(z, ρ) ⊆ B(z, ρ')` (`d(z, ·)` is lower semicontinuous on the slice) and
`ρ² < ρ'²`.

*Size.* 80–120 lines (continuity of a chart on a closure; compact worldline tube; closed ball
inside a larger open ball). -/
def RegularStarBoxClosureCaptureStatement : Prop :=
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
      ∀ ρ ρ' : ℝ, ρ < ρ' → ρ' ≤ s₁ → ∀ (j : Fin m) (p : (K j).lim.Carrier) (τ : ℝ)
        (hl : τ ∈ (K j).lim.times),
        (p, τ) ∈ closure {x : (K j).lim.Carrier × ℝ | ∃ hx : x.2 ∈ (K j).lim.times,
          (K j).lim.toSpaceTime (x.1, ⟨x.2, hx⟩) ∈
            regularParabolicBall hS.ordConnected_times hIn hS.regularPartsCompatible' none z ρ} →
        (K j).lim.toSpaceTime (p, ⟨τ, hl⟩) ∈
          regularParabolicBall hS.ordConnected_times hIn hS.regularPartsCompatible' none z ρ'

/-- **(L-3) Forward robustness of a box chart line in a parabolic ball.** With the hypotheses of
(T-a): for `T = (s₁² + s''²)/2 ≤ ρ²`, `ρ < ρ' ≤ s₁`, a box `j`, `q ∈ int Q_j` and a window time
`τ ∈ I'_j` with `K_j.lim(q, τ) ∈ P(z; ρ)`, and `c` such that every window time `t'` with
`|t' - τ| ≤ c` lies in `[α_j, β_j]`: some neighbourhood `U` of `q` has
`K_j.lim(q', t') ∈ P(z; ρ')` for all `q' ∈ U` and all such `t'`.

*Source.* Journal Definitions 9.3, 9.6; Bamler III `Cl_rrm_conv_pt` (a), l.4804–4806.

*Why true.* If `c < 0` take `U = univ`. Otherwise `τ ∈ [α_j, β_j] ⊆ I'_j`. For `q'` in
`int Q_j` and `t' ∈ [α_j, β_j]` the chart line `K_j.lim(q', ·)` on the interval between `τ` and
`t'` is a worldline of `ℛ^∞` (the restricted regular charts are the atlas), so
`K_j.lim(q', t') = y'(t')` with `y' = K_j.lim(q', τ)(t(z)) ∈ B(z, s')` (`himg`, unscathed
`P(z; s')`). The map `q' ↦ y'` is continuous at `q` (chart continuity, worldline flow between
slices), and `y = y'(q) ∈ B(z, ρ)` (`K_j.lim(q, τ) ∈ P(z; ρ)`), so `d(z, y') < ρ'` near `q`;
with `|t' - t(z)| ≤ T ≤ ρ² < ρ'²`, `K_j.lim(q', t') ∈ P(z; ρ')`.

*Size.* 100–150 lines (chart lines are worldlines; continuity of the worldline flow back to
`t(z)`; upper semicontinuity of `d(z, ·)`). -/
def RegularStarBoxForwardRobustStatement : Prop :=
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
      ∀ ρ ρ' : ℝ, (s₁ ^ 2 + s'' ^ 2) / 2 ≤ ρ ^ 2 → ρ < ρ' → ρ' ≤ s₁ →
      ∀ (j : Fin m) (q : (K j).lim.Carrier), q ∈ interior (Q j) →
      ∀ (τ : ℝ) (hl : τ ∈ (K j).lim.times), |τ - z.time| ≤ (s₁ ^ 2 + s'' ^ 2) / 2 →
        (K j).lim.toSpaceTime (q, ⟨τ, hl⟩) ∈
          regularParabolicBall hS.ordConnected_times hIn hS.regularPartsCompatible' none z ρ →
      ∀ c : ℝ, (∀ t' : ℝ, |t' - τ| ≤ c → |t' - z.time| ≤ (s₁ ^ 2 + s'' ^ 2) / 2 →
          t' ∈ Icc (α j) (β j)) →
        ∃ U ∈ 𝓝 q, ∀ q' ∈ U, ∀ t' : ℝ, |t' - τ| ≤ c →
          |t' - z.time| ≤ (s₁ ^ 2 + s'' ^ 2) / 2 →
          ∃ hl' : t' ∈ (K j).lim.times, (K j).lim.toSpaceTime (q', ⟨t', hl'⟩) ∈
            regularParabolicBall hS.ordConnected_times hIn hS.regularPartsCompatible' none z ρ'

/-! ## The glue -/

/-- **(T-a) ⇐ (L-1) + (L-2) + (L-3).** See the module docstring: the ladder
`D i = P(z; ρ_i)`, `ρ_i = ρ_hi - (ρ_hi - ρ_lo) 2⁻ⁱ`, the margin `η` of (L-1) at `ρ_hi`, output
`η / 2` and `δ = η / 2`. -/
theorem regularStarBoxTubeLadder_of_children (hL1 : RegularStarBoxLebesgueStatement.{u})
    (hL2 : RegularStarBoxClosureCaptureStatement.{u})
    (hL3 : RegularStarBoxForwardRobustStatement.{u}) :
    RegularStarBoxTubeLadderStatement.{u} := by
  intro I P A C W H hS hIn z θ hθ ha hb s' hs' hs'θ hun hcurv hsub s'' s₁ hs'' hs''₁ hs₁
    ms hms m K Q α β hQ hαβ himg hcov
  set T : ℝ := (s₁ ^ 2 + s'' ^ 2) / 2 with hTdef
  set ρlo : ℝ := (s'' + 3 * s₁) / 4 with hρlo
  set ρhi : ℝ := (s'' + 7 * s₁) / 8 with hρhi
  have hlohi : ρlo < ρhi := by rw [hρlo, hρhi]; linarith
  have hhi : ρhi < s₁ := by rw [hρhi]; linarith
  have hlo0 : 0 ≤ ρlo := by rw [hρlo]; linarith
  have hTlo : T ≤ ρlo ^ 2 := by
    rw [hTdef, hρlo]
    nlinarith [mul_pos (sub_pos.2 hs''₁) (by linarith : (0 : ℝ) < s₁ + 7 * s'')]
  let ρ : ℕ → ℝ := fun i => ρhi - (ρhi - ρlo) * (1 / 2 : ℝ) ^ i
  have hρlo_le : ∀ i, ρlo ≤ ρ i := fun i => by
    have h1 : (1 / 2 : ℝ) ^ i ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h2 : 0 ≤ ρhi - ρlo := by linarith
    have := mul_le_mul_of_nonneg_left h1 h2
    simp only [ρ]
    linarith
  have hρ_lt : ∀ i, ρ i < ρ (i + 1) := fun i => by
    have h1 : (0 : ℝ) < (1 / 2 : ℝ) ^ i := by positivity
    have h2 : 0 < ρhi - ρlo := by linarith
    have := mul_pos h2 h1
    simp only [ρ, pow_succ]
    nlinarith
  have hρ_hi : ∀ i, ρ i < ρhi := fun i => by
    have h1 : (0 : ℝ) < (1 / 2 : ℝ) ^ i := by positivity
    have h2 : 0 < ρhi - ρlo := by linarith
    have := mul_pos h2 h1
    simp only [ρ]
    linarith
  obtain ⟨η, hη, hA⟩ := hL1 P C W H hS hIn z θ hθ ha hb s' hs' hs'θ hun hcurv hsub s'' s₁ hs''
    hs''₁ hs₁ ms hms m K Q α β hQ hαβ himg hcov ρhi hhi
  refine ⟨η / 2, half_pos hη, fun N => ⟨fun i =>
    regularParabolicBall hS.ordConnected_times hIn hS.regularPartsCompatible' none z (ρ i),
    ?_, ?_⟩⟩
  · exact regularParabolicBall_mono_of_nonneg _ _ _ none z (by linarith)
      (by linarith [hρlo_le 0, hρlo])
  · intro i _ j p τ hcl
    have hcl' := hcl
    have hταβ : τ ∈ Icc (α j) (β j) :=
      (closure_minimal (fun x hx => hx.2.1) (isClosed_Icc.preimage continuous_snd) hcl :
        (p, τ) ∈ {x : (K j).lim.Carrier × ℝ | x.2 ∈ Icc (α j) (β j)})
    have hτT : |τ - z.time| ≤ T :=
      (closure_minimal (fun x hx => hx.2.2.1)
        (isClosed_le ((continuous_snd.sub continuous_const).abs) continuous_const) hcl :
        (p, τ) ∈ {x : (K j).lim.Carrier × ℝ | |x.2 - z.time| ≤ T})
    have hl : τ ∈ (K j).lim.times := (K j).lim.openTimes_subset (hαβ j hταβ)
    set μ : ℝ := (ρ i + ρ (i + 1)) / 2 with hμ
    have hμlt : ρ i < μ := by rw [hμ]; linarith [hρ_lt i]
    have hμlt' : μ < ρ (i + 1) := by rw [hμ]; linarith [hρ_lt i]
    have hμlo : ρlo ≤ μ := by linarith [hρlo_le i]
    have hx := hL2 P C W H hS hIn z θ hθ ha hb s' hs' hs'θ hun hcurv hsub s'' s₁ hs'' hs''₁ hs₁
      ms hms m K Q α β hQ hαβ himg hcov (ρ i) μ hμlt (by linarith [hρ_hi (i + 1)]) j p τ hl
      (closure_mono (fun x hx => hx.2.2.2) hcl')
    obtain ⟨j₁, q, hq, hs, hxq, hmar⟩ := hA _
      (regularParabolicBall_mono_of_nonneg _ _ _ none z (by linarith)
        (by linarith [hρ_hi (i + 1)]) hx) hτT
    have hx₁ : (K j₁).lim.toSpaceTime (q, ⟨τ, hs⟩) ∈
        regularParabolicBall hS.ordConnected_times hIn hS.regularPartsCompatible' none z μ :=
      hxq ▸ hx
    have hTμ : T ≤ μ ^ 2 := le_trans hTlo (pow_le_pow_left₀ hlo0 hμlo 2)
    obtain ⟨U, hU, hfwd⟩ := hL3 P C W H hS hIn z θ hθ ha hb s' hs' hs'θ hun hcurv hsub s'' s₁
      hs'' hs''₁ hs₁ ms hms m K Q α β hQ hαβ himg hcov μ (ρ (i + 1)) hTμ hμlt'
      (by linarith [hρ_hi (i + 1)]) j₁ q hq τ hs hτT hx₁ η hmar
    refine ⟨j₁, q, hq, hl, hs, hxq.symm, η / 2, half_pos hη, U, hU, fun q' hq' t' ht' ht'z => ?_⟩
    have ht'η : |t' - τ| ≤ η := by linarith
    exact ⟨hmar t' ht'η ht'z, hfwd q' hq' t' ht'η ht'z⟩

/-- **(C-trans) ⇐ (L-1) + (L-2) + (L-3) + (T-b)**: `regularStarBoxChainTransition_of_children`
over `regularStarBoxTubeLadder_of_children`. -/
theorem regularStarBoxChainTransition_of_tubeChildren (hL1 : RegularStarBoxLebesgueStatement.{u})
    (hL2 : RegularStarBoxClosureCaptureStatement.{u})
    (hL3 : RegularStarBoxForwardRobustStatement.{u})
    (htr : RegularStarBoxLadderTransitionStatement.{u}) :
    RegularStarBoxChainTransitionStatement.{u} :=
  regularStarBoxChainTransition_of_children (regularStarBoxTubeLadder_of_children hL1 hL2 hL3) htr

end RicciFlow.Bamler.Structure
