/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RegularStarBoxChainTransitionSplit
import RicciFlow.Bamler.Structure.SliceEDistApproxMidpointProof

/-! # (ii-a) stage slice balls lift into the boxes: base point, one-box step, chaining

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Cl_rrm_conv_pt` (a) (l.4800–4804), citing
Bamler II (arXiv:2008.09298v2), Theorem 9.21(c) and Claim 9.21.1. The child (ii-a)
`RegularStarBoxSliceLiftNearStatement` (`RegularStarBoxSliceLiftSplit.lean`) is split into

* (NL-0) `RegularStarBoxSliceLiftBaseStatement`: for every `ε > 0` and large `k`, a regular
  `X'_{ms k}` is a stage chart point `(K_j.chart k)(ψ(p), t_k)` of a box whose limit
  counterpart `K_j.lim(p, t_k)` lies in `P(z; ε)`;
* (NL-1) `RegularStarBoxSliceLiftStepStatement` (one-box path lift, given the box transition
  (T-b) and the Lebesgue ladder (T-a) of `RegularStarBoxChainTransitionSplit.lean`): for small
  `ε`, every `c > 1` has a step length `δ > 0` such that for large `k` a stage point lifted
  into `B(x₀, ρ)` (`x₀ ∈ P(z; ε)`, `ρ ≤ s'' + ε`) moves, along a stage slice step of length
  `< d ≤ δ`, to a stage point lifted into `B(x₀, ρ + c d)`;
* (NL-2) chaining along a subdivision of a short stage path: **proved** here
  (`sliceEDist_chain_induction`) from the approximate midpoints of the
  slice distance (`exists_sliceEDist_lt_lt_of_lt_add`, (d1-mid)).

The glue `regularStarBoxSliceLiftNear_of_children` is (ii-a) ⇐ (NL-0) + (NL-1) + (T-a) + (T-b):
start at `x₀ = K_j.lim(p, t_k)` with radius `ε'/2`, step with `c = 1 + ε'/(2 s'')`, and stop
at `ε'/2 + c s'' = s'' + ε'`, where `ε' = min ε ε₀`.

Main results:
* `sliceEDist_chain_induction` : (NL-2);
* `regularStarBoxSliceLiftNear_of_children` : (ii-a) ⇐ (NL-0) + (NL-1) + (T-a) + (T-b);
* `nashRowLimitCurvatureRadiusFloor'_of_sliceLiftNearChildren` :
  B1-iii ⇐ (NL-0) + (NL-1) + (ii-b) + (T-a) + (T-b).

Not used: `NashRowStarCoverStatement'`, B / B1 / B1-ii, `Lem_tdrrm` (g), constants of
`Box216BridgeTransport`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter
open DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness RicciFlow.Geometry
open Bamler Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Topology NNReal ENNReal Manifold

universe u uE
namespace RicciFlow.Bamler.Structure

/-! ## (NL-2) Chaining along a subdivision, proved -/

section Chain

variable {J : Set ℝ} {𝓜 : Type u} [TopologicalSpace 𝓜] (𝓢 : RicciFlowSpacetime J 𝓜)

/-- **One step of the chaining.** If a predicate `L` on points with a radius is carried along
every slice step of length `< d ≤ δ` (radius `ρ ↦ ρ + d`, while `ρ + d < s`), then from
`L u ρ` and `d_t(u, v) < s' ≤ δ` with `ρ + s' ≤ s` we get `L v ρ'` for some `ρ' < ρ + s'`. -/
theorem sliceEDist_chain_base {t δ s : ℝ} {L : 𝓜 → ℝ → Prop}
    (hstep : ∀ u v ρ d, L u ρ → 0 < d → d ≤ δ → ρ + d < s →
      𝓢.sliceEDist t u v < ENNReal.ofReal d → L v (ρ + d))
    {u v : 𝓜} {ρ s' : ℝ} (hu : L u ρ) (hs : ρ + s' ≤ s) (hδ : s' ≤ δ)
    (huv : 𝓢.sliceEDist t u v < ENNReal.ofReal s') : ∃ ρ' < ρ + s', L v ρ' := by
  obtain ⟨d, -, hd, hds⟩ := ENNReal.lt_iff_exists_real_btwn.1 huv
  have hds' : d < s' := (ENNReal.ofReal_lt_ofReal_iff'.1 hds).1
  have hdpos : 0 < d := ENNReal.ofReal_pos.1 (lt_of_le_of_lt zero_le hd)
  exact ⟨ρ + d, by linarith, hstep u v ρ d hu hdpos (by linarith) (by linarith) hd⟩

/-- **(NL-2) Chaining along a subdivision of a short slice path.** With `L` carried along slice
steps of length `< d ≤ δ` as in `sliceEDist_chain_base`: from `L u ρ`, `ρ + s' ≤ s`,
`s' ≤ N δ` and `d_t(u, v) < s'` we get `L v ρ'` for some `ρ' < ρ + s'`. Induction on `N`,
splitting `d_t(u, v) < δ + (s' - δ)` at an approximate midpoint (d1-mid). -/
theorem sliceEDist_chain_induction {t δ s : ℝ} (hδ : 0 < δ)
    {L : 𝓜 → ℝ → Prop}
    (hstep : ∀ u v ρ d, L u ρ → 0 < d → d ≤ δ → ρ + d < s →
      𝓢.sliceEDist t u v < ENNReal.ofReal d → L v (ρ + d)) :
    ∀ (N : ℕ) (u v : 𝓜) (ρ s' : ℝ), L u ρ → ρ + s' ≤ s → s' ≤ N * δ →
      𝓢.sliceEDist t u v < ENNReal.ofReal s' → ∃ ρ' < ρ + s', L v ρ' := by
  intro N
  induction N with
  | zero =>
    intro u v ρ s' _ _ hN h
    rw [Nat.cast_zero, zero_mul] at hN
    rw [ENNReal.ofReal_of_nonpos hN] at h
    exact absurd h (ENNReal.not_lt_zero)
  | succ N ih =>
    intro u v ρ s' hu hs hN h
    by_cases hsδ : s' ≤ δ
    · exact sliceEDist_chain_base 𝓢 hstep hu hs hsδ h
    · rw [not_le] at hsδ
      rw [Nat.cast_succ, add_mul, one_mul] at hN
      have hsplit : s' = δ + (s' - δ) := by ring
      have h' : 𝓢.sliceEDist t u v < ENNReal.ofReal δ + ENNReal.ofReal (s' - δ) := by
        rwa [← ENNReal.ofReal_add hδ.le (by linarith), ← hsplit]
      obtain ⟨q, hq₁, hq₂⟩ := exists_sliceEDist_lt_lt_of_lt_add 𝓢 (ENNReal.ofReal_pos.2 hδ)
        (ENNReal.ofReal_pos.2 (by linarith)) h'
      obtain ⟨ρ₁, hρ₁, hL₁⟩ := sliceEDist_chain_base 𝓢 hstep hu (by linarith) le_rfl hq₁
      obtain ⟨ρ', hρ', hL'⟩ := ih q v ρ₁ (s' - δ) hL₁ (by linarith) (by linarith) hq₂
      exact ⟨ρ', by linarith, hL'⟩

/-- Parabolic balls grow with the radius (nonnegative radii). -/
theorem parabolicBall_subset_of_le {x : 𝓜} {r r' : ℝ} (h0 : 0 ≤ r')
    (hle : r' ≤ r) : 𝓢.parabolicBall x r' ⊆ 𝓢.parabolicBall x r := by
  intro w hw
  obtain ⟨v, hv, t', ht', hs⟩ := 𝓢.mem_parabolicNbhd.1 hw
  have hsq : r' ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ h0 hle 2
  exact 𝓢.mem_parabolicNbhd.2
    ⟨v, 𝓢.sliceBall_mono x hle hv, t', ⟨by linarith [ht'.1], by linarith [ht'.2]⟩, hs⟩

end Chain

/-! ## The two open children -/

/-- **(NL-0) The base point lifts near `z`.** With the hypotheses of (ii-a): for every `ε > 0`
and large `k`, a regular `X'_{ms k}` is the stage chart point `(K_j.chart k)(ψ^j_k(p), t_k)` of a
box `j` (`p ∈ Q_j`, `t_k = t(X'_{ms k}) ∈ [α_j, β_j]` a relatively interior stage chart time)
whose limit counterpart `K_j.lim(p, t_k)` lies in `P(z; ε)`.

*Source.* Bamler III `Cl_rrm_conv_pt` (a), l.4798–4802; Bamler II Theorem 9.21(c)
(`converges_iff`).

*Why true.* As in `regularStarBoxBase`: `z = K_j.lim(p_z, s)` with `p_z ∈ int Q_j`,
`s ∈ (α_j, β_j)`; the placement lemma `exists_coords_of_pointConvergesWithin` writes
`X'_{ms k} = (K_j.chart k)(ψ(q_k), τ_k)` with `(q_k, τ_k) → (p_z, s)`, so eventually `q_k ∈ Q_j`,
`τ_k ∈ [α_j, β_j]`, `τ_k` a relatively interior stage time (`eventually_embedding`), and
`K_j.lim(q_k, τ_k) → z` by continuity of the chart. `P(z; ε)` contains a chart neighbourhood of
`z`: a point `K_j.lim(q, τ)` near `z` is the time-`τ` point of the chart worldline through
`K_j.lim(q, t(z)) ∈ B(z, ε)`, with `|τ - t(z)| ≤ ε²`.

*Size.* 80–120 lines (`regularStarBoxBase` plus the chart neighbourhood inside `P(z; ε)`). -/
def RegularStarBoxSliceLiftBaseStatement : Prop :=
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
      ∀ ε : ℝ, 0 < ε →
      ∀ᶠ k in atTop, X' (ms k) ∈ (P (some (ms k))).flow.regularPart →
          ∃ j, ∃ p ∈ Q j, ((X' (ms k)).time : ℝ) ∈ Icc (α j) (β j) ∧
            ∃ hs : ((X' (ms k)).time : ℝ) ∈ ((K j).chart k).openTimes,
            ∃ hl : ((X' (ms k)).time : ℝ) ∈ (K j).lim.times,
              (K j).lim.toSpaceTime (p, ⟨_, hl⟩) ∈ regularParabolicBall hS.ordConnected_times
                hIn hS.regularPartsCompatible' none z ε ∧
              X' (ms k) = ((K j).chart k).toSpaceTime ((K j).toCarrier k p, ⟨_, hs.1⟩)

/-- **(NL-1) One-box path lift with length control, given the box transition.** Assume the
Lebesgue ladder (T-a) `RegularStarBoxTubeLadderStatement` and the stage box transition (T-b)
`RegularStarBoxLadderTransitionStatement`. With the hypotheses of (ii-a) (without `X'`): there
is `ε₀ > 0` such that for `0 < ε ≤ ε₀` and every `c > 1` there is a step length `δ > 0` with:
for large `k`, every stage time `τ`, `x₀ ∈ P(z; ε)` and `ρ ≤ s'' + ε`, if a regular stage point
`u` is a stage chart point `(K_j.chart k)(ψ(p), τ)` of a box (`p ∈ Q_j`, `τ ∈ [α_j, β_j]` a
relatively interior stage time) with `K_j.lim(p, τ) ∈ B(x₀, ρ)`, and `d_τ(u, v) < d ≤ δ` in the
stage regular part, then `v` is such a stage chart point `(K_{j₁}.chart k)(ψ(p₁), τ)` with
`K_{j₁}.lim(p₁, τ) ∈ B(x₀, ρ + c d)`.

*Source.* Bamler III `Cl_rrm_conv_pt` (a), l.4800–4804; Bamler II Theorem 9.21(c)
(`metric_tendsto`: the pulled-back stage metrics `(ψ^j_k)^* g^{ms k}_τ → g^∞_τ` in `C⁰`,
uniformly on the compact `Q_j`) and Claim 9.21.1 (`TransitionsTendstoId`; here through (T-b)).

*Why true.* Take `ε₀` from (ii-b) (`regularParabolicBallSliceDepth`): `K_j.lim(p, τ) ∈
B(x₀, s'' + ε) ⊆ P(z; r)`, `r = (s'' + s₁)/2`, a set at positive distance from the edge of the
box cover of the compact tube of (T-a). Let `3δ` be a Lebesgue number of that cover. Re-express
`u` (by (T-b) at `t' = τ`, or directly by the cover) in a box `j₁` whose interior contains the
limit `2δ`-ball around `K_j.lim(p, τ)` in its time-`τ` chart slice. For large `k` the stage
metric pulled back by `ψ^{j₁}_k` is `c`-bi-Lipschitz to `g^∞_τ` on that ball, so a stage chain
from `u` of length `< d ≤ δ` cannot leave the image of the ball (it would cross the image of
the sphere of radius `2δ`, of stage length `≥ 2δ/c > d` for `c < 2`; larger `c` follow from
`c = 3/2`), and its endpoint is `v = (K_{j₁}.chart k)(ψ(p₁), τ)` with
`d^∞_τ(K_{j₁}.lim(p, τ), K_{j₁}.lim(p₁, τ)) ≤ c d`; the triangle inequality in `B(x₀, ·)`
finishes.

*Size.* 200–250 lines (Lebesgue number of the box cover; bi-Lipschitz comparison of chart
distances from `metric_tendsto`; exit argument for short chains). -/
def RegularStarBoxSliceLiftStepStatement : Prop :=
  RegularStarBoxTubeLadderStatement.{u} → RegularStarBoxLadderTransitionStatement.{u} →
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
      ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ c : ℝ, 1 < c → ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ k in atTop, ∀ τ : ℝ,
        ∀ x₀ ∈ regularParabolicBall hS.ordConnected_times hIn hS.regularPartsCompatible' none z ε,
        ∀ ρ : ℝ, ρ ≤ s'' + ε →
        ∀ (u v : (P (some (ms k))).flow.regularPart) (d : ℝ), 0 < d → d ≤ δ →
          (regularSpacetime hS.ordConnected_times hIn hS.regularPartsCompatible'
            (some (ms k))).sliceEDist τ u v < ENNReal.ofReal d →
          (∃ j, ∃ p ∈ Q j, τ ∈ Icc (α j) (β j) ∧
            ∃ hs : τ ∈ ((K j).chart k).openTimes, ∃ hl : τ ∈ (K j).lim.times,
              (K j).lim.toSpaceTime (p, ⟨τ, hl⟩) ∈ regularSliceBall hS.ordConnected_times hIn
                hS.regularPartsCompatible' none x₀ ρ ∧
              (u : (P (some (ms k))).flow.SpaceTime) =
                ((K j).chart k).toSpaceTime ((K j).toCarrier k p, ⟨τ, hs.1⟩)) →
          ∃ j, ∃ p ∈ Q j, τ ∈ Icc (α j) (β j) ∧
            ∃ hs : τ ∈ ((K j).chart k).openTimes, ∃ hl : τ ∈ (K j).lim.times,
              (K j).lim.toSpaceTime (p, ⟨τ, hl⟩) ∈ regularSliceBall hS.ordConnected_times hIn
                hS.regularPartsCompatible' none x₀ (ρ + c * d) ∧
              (v : (P (some (ms k))).flow.SpaceTime) =
                ((K j).chart k).toSpaceTime ((K j).toCarrier k p, ⟨τ, hs.1⟩)

/-! ## The glue -/

/-- **(ii-a) ⇐ (NL-0) + (NL-1) + (T-a) + (T-b).** Put `ε' = min ε ε₀`, `c = 1 + ε'/(2 s'')`
and take the step length `δ` of (NL-1). For large `k`, (NL-0) writes `X'_{ms k}` as a box chart
point with limit counterpart `x₀ ∈ P(z; ε')`; it is lifted into `B(x₀, ε'/2)`. Chaining (NL-2)
the steps of (NL-1) along `d_{t_k}(X'_{ms k}, y) < s''` lifts `y` into `B(x₀, ε'/2 + c ρ)` with
`ρ < s''`, inside `B(x₀, s'' + ε)`, and `P(z; ε') ⊆ P(z; ε)`. -/
theorem regularStarBoxSliceLiftNear_of_children
    (hbase : RegularStarBoxSliceLiftBaseStatement.{u})
    (hstep : RegularStarBoxSliceLiftStepStatement.{u})
    (hlad : RegularStarBoxTubeLadderStatement.{u})
    (htr : RegularStarBoxLadderTransitionStatement.{u}) :
    RegularStarBoxSliceLiftNearStatement.{u} := by
  intro I P A C W H hS hIn z θ hθ ha hb s' hs' hs'θ hun hcurv hsub X' hX' s'' s₁ hs'' hs''₁ hs₁
    ms hms m K Q α β hQ hαβ himg hcov ε hε
  obtain ⟨ε₀, hε₀, hst⟩ := hstep hlad htr P C W H hS hIn z θ hθ ha hb s' hs' hs'θ hun hcurv hsub
    s'' s₁ hs'' hs''₁ hs₁ ms hms m K Q α β hQ hαβ himg hcov
  have hε' : 0 < min ε ε₀ := lt_min hε hε₀
  have hε'ε : min ε ε₀ ≤ ε := min_le_left _ _
  have hq : 0 < min ε ε₀ / (2 * s'') := by positivity
  have hc1 : 1 < 1 + min ε ε₀ / (2 * s'') := by linarith
  have hcs : (1 + min ε ε₀ / (2 * s'')) * s'' = s'' + min ε ε₀ / 2 := by
    field_simp
  obtain ⟨δ, hδ, hev⟩ := hst (min ε ε₀) hε' (min_le_right _ _) _ hc1
  filter_upwards [hbase P C W H hS hIn z θ hθ ha hb s' hs' hs'θ hun hcurv hsub X' hX' s'' s₁ hs''
    hs''₁ hs₁ ms hms m K Q α β hQ hαβ himg hcov (min ε ε₀) hε', hev] with k hk hk'
  intro hX y hy
  obtain ⟨j₀, p₀, hp₀, hτ₀, hs₀, hl₀, hx₀, hXeq⟩ := hk hX
  set ε' := min ε ε₀ with hε'def
  set c := 1 + ε' / (2 * s'') with hcdef
  set x₀ := (K j₀).lim.toSpaceTime (p₀, ⟨_, hl₀⟩) with hx₀def
  have hx₀reg : x₀ ∈ (P none).flow.regularPart := by
    have h := hx₀
    unfold regularParabolicBall at h
    split_ifs at h with hz
    · obtain ⟨w, -, hw⟩ := h
      exact hw ▸ w.2
    · exact absurd h (notMem_empty _)
  have hPmono : regularParabolicBall hS.ordConnected_times hIn hS.regularPartsCompatible' none z
      ε' ⊆ regularParabolicBall hS.ordConnected_times hIn hS.regularPartsCompatible' none z ε := by
    unfold regularParabolicBall
    split_ifs with hz
    · exact image_mono (parabolicBall_subset_of_le (regularSpacetime hS.ordConnected_times hIn
        hS.regularPartsCompatible' none) hε'.le hε'ε)
    · exact subset_rfl
  let L : (P (some (ms k))).flow.regularPart → ℝ → Prop := fun u ρ =>
    ∃ j, ∃ p ∈ Q j, ((X' (ms k)).time : ℝ) ∈ Icc (α j) (β j) ∧
      ∃ hs : ((X' (ms k)).time : ℝ) ∈ ((K j).chart k).openTimes,
      ∃ hl : ((X' (ms k)).time : ℝ) ∈ (K j).lim.times,
        (K j).lim.toSpaceTime (p, ⟨_, hl⟩) ∈ regularSliceBall hS.ordConnected_times hIn
          hS.regularPartsCompatible' none x₀ (ε' / 2 + c * ρ) ∧
        (u : (P (some (ms k))).flow.SpaceTime) =
          ((K j).chart k).toSpaceTime ((K j).toCarrier k p, ⟨_, hs.1⟩)
  have hL0 : L ⟨X' (ms k), hX⟩ 0 := by
    refine ⟨j₀, p₀, hp₀, hτ₀, hs₀, hl₀, ?_, hXeq⟩
    rw [mul_zero, add_zero]
    exact mem_regularSliceBall_self hx₀reg (by positivity)
  have hstepL : ∀ u v ρ d, L u ρ → 0 < d → d ≤ δ → ρ + d < s'' →
      (regularSpacetime hS.ordConnected_times hIn hS.regularPartsCompatible'
        (some (ms k))).sliceEDist ((X' (ms k)).time : ℝ) u v < ENNReal.ofReal d →
      L v (ρ + d) := by
    intro u v ρ d hu hd hdδ hρd huv
    have hcρ : c * ρ ≤ c * s'' := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    obtain ⟨j, p, hp, hτj, hs, hl, hmem, hv⟩ :=
      hk' _ x₀ hx₀ (ε' / 2 + c * ρ) (by linarith) u v d hd hdδ huv hu
    exact ⟨j, p, hp, hτj, hs, hl,
      regularSliceBall_mono _ (le_of_eq (by ring)) hmem, hv⟩
  have hN : s'' ≤ (⌈s'' / δ⌉₊ : ℝ) * δ := (div_le_iff₀ hδ).1 (Nat.le_ceil _)
  obtain ⟨ρ, hρ, hLy⟩ := sliceEDist_chain_induction (regularSpacetime hS.ordConnected_times hIn
    hS.regularPartsCompatible' (some (ms k))) hδ hstepL ⌈s'' / δ⌉₊ ⟨X' (ms k), hX⟩ y 0 s'' hL0
    (by linarith) hN hy.2
  obtain ⟨j, p, hp, hτj, hs, hl, hmem, hyeq⟩ := hLy
  have hcρ : c * ρ ≤ c * s'' := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  exact ⟨j, p, hp, hτj, hs, hl, ⟨x₀, hPmono hx₀, regularSliceBall_mono _ (by linarith) hmem⟩,
    hyeq⟩

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]

/-- **B1-iii over (NL-0), (NL-1), (ii-b), (T-a), (T-b)**:
`nashRowLimitCurvatureRadiusFloor'_of_sliceChildren_ladderChildren` with (ii-a) from
`regularStarBoxSliceLiftNear_of_children`. -/
theorem nashRowLimitCurvatureRadiusFloor'_of_sliceLiftNearChildren
    (hbase : RegularStarBoxSliceLiftBaseStatement.{u})
    (hstep : RegularStarBoxSliceLiftStepStatement.{u})
    (hB : RegularParabolicBallSliceDepthStatement.{u})
    (hlad : RegularStarBoxTubeLadderStatement.{u})
    (htr : RegularStarBoxLadderTransitionStatement.{u}) :
    NashRowLimitCurvatureRadiusFloorStatement'.{u} E :=
  nashRowLimitCurvatureRadiusFloor'_of_sliceChildren_ladderChildren
    (regularStarBoxSliceLiftNear_of_children hbase hstep hlad htr) hB hlad htr

end RicciFlow.Bamler.Structure
