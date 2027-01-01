/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RegularStarBoxLiftingSplit

/-! # (B-ii) slice lifting over two children: stage-to-limit lift, limit depth

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Cl_rrm_conv_pt` (a) (l.4800–4804),
citing Bamler II, Theorem 9.21(c) and Claim 9.21.1. The child (B-ii)
`RegularStarBoxSliceLiftStatement` (`RegularStarBoxLiftingSplit.lean`) of
`regularStarBoxLifting_of_sliceLift_chain` is split, with `r = (s'' + s₁)/2`, into

* (ii-a) `RegularStarBoxSliceLiftNearStatement` (stage → limit): for every `ε > 0` and large
  `k`, every `y ∈ B(X'_{ms k}, s'')` is a stage chart point `(K_j.chart k)(ψ^j_k(p), t_k)` of a
  box (`p ∈ Q_j`, `t_k ∈ [α_j, β_j]`, relatively interior stage time) whose limit counterpart
  `K_j.lim(p, t_k)` lies in the limit slice ball `B(x₀, s'' + ε)` of some `x₀ ∈ P(z; ε)`;
* (ii-b) `RegularParabolicBallSliceDepthStatement` (limit only): for some `ε > 0`, every point
  of a limit slice ball `B(x₀, s'' + ε)` with `x₀ ∈ P(z; ε)` lies in `P(z; r)`.

The glue `regularStarBoxSliceLift_of_children` is (B-ii) ⇐ (ii-a) + (ii-b) (take `ε` from
(ii-b)).

Main results:
* `regularStarBoxSliceLift_of_children` : (B-ii) ⇐ (ii-a) + (ii-b);
* `regularStarBoxLifting_of_sliceChildren_chain` : (B) ⇐ (ii-a) + (ii-b) + (B-iii);
* `nashRowLimitCurvatureRadiusFloor'_of_sliceChildren_chain` : B1-iii ⇐ (ii-a) + (ii-b) + (B-iii).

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

/-! ## The two children -/

/-- **(ii-a) Stage slice balls lift into the boxes, near a limit slice ball.** With the
hypotheses of (B-ii): for every `ε > 0` and large `k`, whenever `X'_{ms k}` is regular, every
`y ∈ B(X'_{ms k}, s'')` (slice of `ℛ^{ms k}`, time `t_k = t(X'_{ms k})`) is the stage chart point
`(K_j.chart k)(ψ^j_k(p), t_k)` of some box `j`, with `p ∈ Q_j`, `t_k ∈ [α_j, β_j]` a relatively
interior stage time, whose limit counterpart `K_j.lim(p, t_k)` lies in the limit slice ball
`B(x₀, s'' + ε)` of some `x₀ ∈ P(z; ε)`.

*Source.* Bamler III `Cl_rrm_conv_pt` (a), l.4800–4804; Bamler II Theorem 9.21(c) (chartwise
`converges_iff`, `metric_tendsto`) and Claim 9.21.1 (`TransitionsTendstoId`).

*Why true.* As in (B-i) (`regularStarBoxBase`), `X'_{ms k} = (K_{j₀}.chart k)(ψ(q_k), t_k)` with
`x₀_k = K_{j₀}.lim(q_k, t_k) → z`, so `x₀_k ∈ P(z; ε)` for large `k` (`z` is interior in time and
`P(z; ε)` contains a chart neighbourhood of `z`). The stage distance `d_{t_k}(X'_{ms k}, y) < s''`
is an infimum over chains of chart distances, i.e. of `g_{t_k}`-path lengths; such a path lifts
box by box through the injective local diffeomorphisms `ψ^j_k` (`metric_tendsto`: `C⁰`-close
metrics, uniformly on the compact `Q_j`; Claim 9.21.1 at the finitely many box pairs; a
Lebesgue number of the cover of the compact deep part of `P(z; s₁)` by box interiors) to a
`g^∞_{t_k}`-path from `x₀_k` of length `< s'' (1 + o(1)) < s'' + ε`. The lift stays inside the
box interiors because its points lie in `B(x₀_k, s'' + ε) ⊆ P(z; r) ⊆ P(z; s₁)` (this is (ii-b)
for small `ε`, and the statement for larger `ε` follows from it for smaller ones). So the
endpoint is a stage chart point `(K_j.chart k)(ψ(p), t_k)` with `K_j.lim(p, t_k)` in
`B(x₀_k, s'' + ε)`.

*Size.* 200–300 lines (to be split: one-box path lift with length comparison; box transition;
chain over a Lebesgue subdivision). -/
def RegularStarBoxSliceLiftNearStatement : Prop :=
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
      ∀ᶠ k in atTop, ∀ hX : X' (ms k) ∈ (P (some (ms k))).flow.regularPart,
        ∀ y ∈ (regularSpacetime hS.ordConnected_times hIn hS.regularPartsCompatible'
            (some (ms k))).sliceBall ⟨X' (ms k), hX⟩ s'',
          ∃ j, ∃ p ∈ Q j, ((X' (ms k)).time : ℝ) ∈ Icc (α j) (β j) ∧
            ∃ hs : ((X' (ms k)).time : ℝ) ∈ ((K j).chart k).openTimes,
            ∃ hl : ((X' (ms k)).time : ℝ) ∈ (K j).lim.times,
              (∃ x₀ ∈ regularParabolicBall hS.ordConnected_times hIn hS.regularPartsCompatible'
                  none z ε,
                (K j).lim.toSpaceTime (p, ⟨_, hl⟩) ∈ regularSliceBall hS.ordConnected_times hIn
                  hS.regularPartsCompatible' none x₀ (s'' + ε)) ∧
              (y : (P (some (ms k))).flow.SpaceTime) =
                ((K j).chart k).toSpaceTime ((K j).toCarrier k p, ⟨_, hs.1⟩)

/-- **(ii-b) Limit slice balls near `z` stay in `P(z; r)`.** In the limit flow, with `P(z; s')`
unscathed and `|Rm| ≤ s'⁻²` on it, and `0 < s'' < s₁ < s'`: for some `ε > 0`, every point of a
limit slice ball `B(x₀, s'' + ε)` (slice of `ℛ^∞` at `t(x₀)`) with `x₀ ∈ P(z; ε)` lies in
`P(z; (s'' + s₁)/2)`. A statement about the limit flow alone.

*Source.* Bamler III `Cl_rrm_conv_pt` (a), l.4802–4804 ("bounded distortion of distances");
journal Definitions 9.2, 9.6 (`sliceBall`, `parabolicBall`, `IsUnscathed`).

*Why true.* Put `r = (s'' + s₁)/2`, `x₀ = y(t)` with `y ∈ B(z, ε)`, `|t - t(z)| ≤ ε²`. The flow
map `Φ : B(z, s') → ℛ^∞_t`, `v ↦ v(t)`, is defined (unscathed) and an open embedding, and on
`P(z; s')` the bound `|Ric| ≤ (n - 1) s'⁻²` makes `Φ` and its inverse `λ`-Lipschitz for path
lengths with `λ = exp((n - 1) ε² / s'²)`. A chain / path from `x₀` of length `< s'' + ε` pulls
back, while it stays in `Φ(B(z, s'))`, to a path from `y` of length `< λ(s'' + ε)`, hence into
`B(z, ρ)` with `ρ = ε + λ(s'' + ε) < r` for small `ε`; since `cl B(z, ρ) ⊆ B(z, s')` is compact
(unscathed), `Φ(cl B(z, ρ))` is compact in the open `Φ(B(z, s'))`, so the path never leaves.
Its endpoint is `v(t)` with `v ∈ B(z, ρ) ⊆ B(z, r)` and `|t - t(z)| ≤ ε² ≤ r²`, i.e. in `P(z; r)`.

*Size.* 150–250 lines (worldline distance distortion under `|Rm| ≤ s'⁻²`; the open-closed
argument along chains of chart distances). -/
def RegularParabolicBallSliceDepthStatement : Prop :=
  ∀ {I : Option ℕ → Set ℝ} (P : ∀ o, MetricFlowPair.{u} (I o)) {A : Set ℝ}
    (C : MetricFlow.Correspondence.{u, u} (fun o => (P o).flow) A) (W : Set ℝ) (H : ℝ≥0)
    (hS : Setting P C W H) (hIn : ∀ o, (P o).times.Nontrivial),
    ∀ (z : (P none).flow.SpaceTime) (θ : ℝ), 0 < θ →
    (∃ a ∈ (P none).times, a < (z.time : ℝ) - θ ^ 2) →
    (∃ b ∈ (P none).times, (z.time : ℝ) + θ ^ 2 < b) →
    ∀ s' : ℝ, 0 < s' → s' < θ →
      RegularUnscathed hS.ordConnected_times hIn hS.regularPartsCompatible' none z s' →
      RegularCurvatureBound hS.ordConnected_times hIn hS.regularPartsCompatible' none z s' →
    ∀ s'' s₁ : ℝ, 0 < s'' → s'' < s₁ → s₁ < s' →
      ∃ ε : ℝ, 0 < ε ∧
        ∀ x₀ ∈ regularParabolicBall hS.ordConnected_times hIn hS.regularPartsCompatible' none z ε,
        ∀ x ∈ regularSliceBall hS.ordConnected_times hIn hS.regularPartsCompatible' none x₀
            (s'' + ε),
          x ∈ regularParabolicBall hS.ordConnected_times hIn hS.regularPartsCompatible' none z
            ((s'' + s₁) / 2)

/-! ## The glue -/

/-- **(B-ii) ⇐ (ii-a) + (ii-b).** Take `ε` from (ii-b); (ii-a) at that `ε` writes each
`y ∈ B(X'_{ms k}, s'')` as a stage chart point whose limit counterpart lies in `B(x₀, s'' + ε)`
for some `x₀ ∈ P(z; ε)`, hence in `P(z; (s'' + s₁)/2)` by (ii-b). -/
theorem regularStarBoxSliceLift_of_children (hA : RegularStarBoxSliceLiftNearStatement.{u})
    (hB : RegularParabolicBallSliceDepthStatement.{u}) : RegularStarBoxSliceLiftStatement.{u} := by
  intro I P A C W H hS hIn z θ hθ ha hb s' hs' hs'θ hun hcurv hsub X' hX' s'' s₁ hs'' hs''₁ hs₁
    ms hms m K Q α β hQ hαβ himg hcov
  obtain ⟨ε, hε, hdeep⟩ :=
    hB P C W H hS hIn z θ hθ ha hb s' hs' hs'θ hun hcurv s'' s₁ hs'' hs''₁ hs₁
  filter_upwards [hA P C W H hS hIn z θ hθ ha hb s' hs' hs'θ hun hcurv hsub X' hX' s'' s₁ hs''
    hs''₁ hs₁ ms hms m K Q α β hQ hαβ himg hcov ε hε] with k hk hX y hy
  obtain ⟨j, p, hp, hτ, hs, hl, ⟨x₀, hx₀, hx⟩, hyeq⟩ := hk hX y hy
  exact ⟨j, p, hp, hτ, hs, hl, hdeep x₀ hx₀ _ hx, hyeq⟩

/-- **(B) over (ii-a), (ii-b), (B-iii)**: `regularStarBoxLifting_of_sliceLift_chain` with (B-ii)
from `regularStarBoxSliceLift_of_children`. -/
theorem regularStarBoxLifting_of_sliceChildren_chain
    (hA : RegularStarBoxSliceLiftNearStatement.{u})
    (hB : RegularParabolicBallSliceDepthStatement.{u})
    (hBiii : RegularStarBoxChainStatement.{u}) : RegularStarBoxLiftingStatement.{u} :=
  regularStarBoxLifting_of_sliceLift_chain (regularStarBoxSliceLift_of_children hA hB) hBiii

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]

/-- **B1-iii over (ii-a), (ii-b), (B-iii)**: `nashRowLimitCurvatureRadiusFloor'_of_sliceLift_chain`
with (B-ii) from `regularStarBoxSliceLift_of_children`. -/
theorem nashRowLimitCurvatureRadiusFloor'_of_sliceChildren_chain
    (hA : RegularStarBoxSliceLiftNearStatement.{u})
    (hB : RegularParabolicBallSliceDepthStatement.{u})
    (hBiii : RegularStarBoxChainStatement.{u}) :
    NashRowLimitCurvatureRadiusFloorStatement'.{u} E :=
  nashRowLimitCurvatureRadiusFloor'_of_sliceLift_chain
    (regularStarBoxSliceLift_of_children hA hB) hBiii

end RicciFlow.Bamler.Structure
