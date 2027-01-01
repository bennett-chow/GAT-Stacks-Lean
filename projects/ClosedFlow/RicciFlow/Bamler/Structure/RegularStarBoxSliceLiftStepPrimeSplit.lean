/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RegularStarBoxSliceLiftStepPrime
import RicciFlow.Bamler.Structure.RegularStarBoxForwardRobustProof
import RicciFlow.Bamler.Structure.RegularStarBoxLebesgueProof
import RicciFlow.Bamler.Structure.RegularStarBoxClosureCaptureProof

/-! # (NL-1′) split into a rebase step (S-1) and a one-box exit step (S-2)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Cl_rrm_conv_pt` (a) (l.4800–4804), citing
Bamler II (arXiv:2008.09298v2), Theorem 9.21(a), (c) and Claim 9.21.1.

## Truth check of (NL-1′) (J430)

`RegularStarBoxSliceLiftStepStatement'` survives the variants of the J416 toy. A box chart
translated by a fixed `η ≠ 0` (or by `η_k` with `η_k ↛ 0`) is not a `ConvergenceChart`: with
the constant sequence `q n = (p, t)`, `converges_iff` (`⇐`) forces `ψ_k(p) → K.lim(p, t)`
within the correspondence, i.e. `η_k → 0`; rotations and other vanishing perturbations are
absorbed by `ι` for large `k`. `metric_tendsto` is uniform on the compact `Q_j` and on
`[α_j, β_j] ⊆ K_j.lim.times`, so the metric distortion is uniform. Boxes meeting only along
their boundaries are excluded from the Lebesgue argument, since the cover hypothesis uses
`interior (Q j) × (α_j, β_j)` over the open `P(z; s₁)`. The moved point `v` is **not** assumed
to have a box lift; (S-2) produces it (exit argument). Uniformity over `u`, `τ`, `x₀`, `ρ` is
obtained in (S-1) from compactness of `Q_j × [α_j, β_j]` (contradiction along a subsequence,
using `converges_iff` of the two boxes).

## The split

* (S-1) `RegularStarBoxSliceStepRebaseStatement`: for large `k`, a stage point lifted into a
  box with limit counterpart in `B(x₀, ρ)` is re-expressed in a box `j₁` with limit counterpart
  in `B(x₀, ρ + ι)` and a carrier ball of fixed radius `r₀` (room) inside `Q_{j₁}`.
* (S-2) `RegularStarBoxSliceStepExitStatement`: inside one box with room `r₀`, a stage step of
  length `< d ≤ δ` stays in the box image and moves the limit counterpart by `< c d`.

Main results:
* `regularSliceBall_trans`: the triangle inequality for `regularSliceBall` (proved);
* `regularStarBoxSliceLiftStepPrime_of_children`: (NL-1′) ⇐ (S-1) + (S-2);
* `regularStarBoxTubeLadder`: (T-a) proved (J421, J425, J426);
* `nashRowLimitCurvatureRadiusFloor'_of_sliceStepChildren`: B1-iii ⇐ (S-1) + (S-2) + (ii-b).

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

/-! ## The triangle inequality for regular slice balls, proved -/

section Triangle

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)}
  {hI : ∀ o, (P o).times.OrdConnected} {hIn : ∀ o, (P o).times.Nontrivial}
  {hcompat : RegularPartsCompatible P}

/-- **Triangle inequality for regular slice balls**: `y ∈ B(x, r₁)` and `w ∈ B(y, r₂)` give
`w ∈ B(x, r₁ + r₂)` (`sliceEDist_triangle`). -/
theorem regularSliceBall_trans {o : Option ℕ} {x y w : (P o).flow.SpaceTime} {r₁ r₂ : ℝ}
    (hy : y ∈ regularSliceBall hI hIn hcompat o x r₁)
    (hw : w ∈ regularSliceBall hI hIn hcompat o y r₂) :
    w ∈ regularSliceBall hI hIn hcompat o x (r₁ + r₂) := by
  unfold regularSliceBall at hy hw ⊢
  split_ifs at hy with hx
  · obtain ⟨y', hy', rfl⟩ := hy
    rw [dite_eq_left y'.2] at hw
    obtain ⟨w', hw', rfl⟩ := hw
    rw [dite_eq_left hx]
    refine ⟨w', ?_, rfl⟩
    obtain ⟨hty, hdy⟩ := hy'
    obtain ⟨htw, hdw⟩ := hw'
    have hr₁ : 0 < r₁ := by
      by_contra h
      rw [ENNReal.ofReal_of_nonpos (not_lt.1 h)] at hdy
      exact ENNReal.not_lt_zero hdy
    have hr₂ : 0 < r₂ := by
      by_contra h
      rw [ENNReal.ofReal_of_nonpos (not_lt.1 h)] at hdw
      exact ENNReal.not_lt_zero hdw
    have hy'x : (⟨y'.1, y'.2⟩ : (P o).flow.regularPart) = y' := rfl
    rw [hy'x] at hdw htw
    refine ⟨htw.trans hty, ?_⟩
    rw [hty] at hdw
    calc (regularSpacetime hI hIn hcompat o).sliceEDist _ ⟨x, hx⟩ w'
        ≤ (regularSpacetime hI hIn hcompat o).sliceEDist _ ⟨x, hx⟩ y' +
          (regularSpacetime hI hIn hcompat o).sliceEDist _ y' w' :=
          (regularSpacetime hI hIn hcompat o).sliceEDist_triangle _ _ _ _
      _ < ENNReal.ofReal r₁ + ENNReal.ofReal r₂ := ENNReal.add_lt_add hdy hdw
      _ = ENNReal.ofReal (r₁ + r₂) := (ENNReal.ofReal_add hr₁.le hr₂.le).symm
  · exact absurd hy (notMem_empty _)

end Triangle

/-! ## The children -/

/-- **(S-1) Rebase into a box with room.** With the hypotheses of (NL-1′) (without (T-a),
(T-b), both proved): there are `ε₀ > 0` and a room radius `r₀ > 0` such that for `0 < ε ≤ ε₀`,
every `ι > 0` and large `k`, every stage time `τ`, `x₀ ∈ P(z; ε)` and `ρ ≤ s'' + ε`: a regular
stage point `u = (K_j.chart k)(ψ^j_k(p), τ)` of a box (`p ∈ Q_j`, `τ ∈ [α_j, β_j]` a relatively
interior stage time) with `K_j.lim(p, τ) ∈ B(x₀, ρ)` equals `(K_{j₁}.chart k)(ψ^{j₁}_k(p₁), τ)`
for a box `j₁`, `p₁ ∈ Q_{j₁}`, `τ ∈ [α_{j₁}, β_{j₁}]` a relatively interior stage time, with
`K_{j₁}.lim(p₁, τ) ∈ B(x₀, ρ + ι)` and the carrier ball `B_{g^∞_τ}(p₁, r₀) ⊆ Q_{j₁}`.

*Source.* Bamler III `Cl_rrm_conv_pt` (a), l.4800–4806; Bamler II Theorem 9.21(c)
(`converges_iff`) and Claim 9.21.1.

*Why true.* For `ε₀` small, `B(x₀, s'' + ε) ⊆ P(z; (s'' + s₁)/2)` (distance distortion along
worldlines under `RegularCurvatureBound` in the unscathed `P(z; s')`). The compact tube over
`P(z; (s'' + s₁)/2)` (J421's compact neighbourhood) is covered by the open box interiors;
a Lebesgue argument (lower semicontinuity of the room `sup {r : B_{g^∞_t}(q, r) ⊆ Q_j}` in
`(q, t)`, continuous dependence of `g^∞_t` on `t`) gives a room `2 r₀` and a time margin
(`regularStarBoxLebesgue`) at every tube point. Re-expressing `u` in the box `j₁` of its limit
counterpart `x = K_j.lim(p, τ)`: by contradiction along a subsequence of failing
`(p_k, τ_k) → (p, τ)` in the compact `Q_j × [α_j, β_j]` (finitely many `j`, `j₁`),
`converges_iff` of `K_j` (`⇐`) and of `K_{j₁}` (`⇒`) give `p₁_k → q` with
`K_{j₁}.lim(q, τ) = x` (injectivity of `toCarrier` and of the stage chart), so the limit
counterparts are eventually `ι`-close and `B(p₁_k, r₀) ⊆ B(q, 2 r₀) ⊆ Q_{j₁}`. The time margin
makes `τ` relatively interior for `K_{j₁}.chart k` (`eventually_embedding`: chart times contain
`K_{j₁}.lim.times`).

*Size.* 200–260 lines. -/
def RegularStarBoxSliceStepRebaseStatement : Prop :=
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
      ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∀ ι : ℝ, 0 < ι →
      ∀ᶠ k in atTop, ∀ τ : ℝ,
        ∀ x₀ ∈ regularParabolicBall hS.ordConnected_times hIn hS.regularPartsCompatible' none z ε,
        ∀ ρ : ℝ, ρ ≤ s'' + ε →
        ∀ u : (P (some (ms k))).flow.regularPart,
          (∃ j, ∃ p ∈ Q j, τ ∈ Icc (α j) (β j) ∧
            ∃ hs : τ ∈ ((K j).chart k).openTimes, ∃ hl : τ ∈ (K j).lim.times,
              (K j).lim.toSpaceTime (p, ⟨τ, hl⟩) ∈ regularSliceBall hS.ordConnected_times hIn
                hS.regularPartsCompatible' none x₀ ρ ∧
              (u : (P (some (ms k))).flow.SpaceTime) =
                ((K j).chart k).toSpaceTime ((K j).toCarrier k p, ⟨τ, hs.1⟩)) →
          ∃ j, ∃ p ∈ Q j, τ ∈ Icc (α j) (β j) ∧
            ∃ hs : τ ∈ ((K j).chart k).openTimes, ∃ hl : τ ∈ (K j).lim.times,
              (K j).lim.toSpaceTime (p, ⟨τ, hl⟩) ∈ regularSliceBall hS.ordConnected_times hIn
                hS.regularPartsCompatible' none x₀ (ρ + ι) ∧
              (u : (P (some (ms k))).flow.SpaceTime) =
                ((K j).chart k).toSpaceTime ((K j).toCarrier k p, ⟨τ, hs.1⟩) ∧
              ∀ q : (K j).lim.Carrier,
                riemannianEDistOf (I := 𝓡 (K j).lim.dim) ((K j).lim.metric τ) p q <
                  ENNReal.ofReal r₀ → q ∈ Q j

/-- **(S-2) One-box exit step.** With the hypotheses of (NL-1′): for every room radius
`r₀ > 0` and every `c > 1` there is `δ > 0` such that for large `k`, every box `j`, relatively
interior stage time `τ ∈ [α_j, β_j]` and `p ∈ Q_j` with `B_{g^∞_τ}(p, r₀) ⊆ Q_j`: if
`u = (K_j.chart k)(ψ^j_k(p), τ)` and `d_τ(u, v) < d ≤ δ` in the stage regular part, then
`v = (K_j.chart k)(ψ^j_k(p₁), τ)` for some `p₁ ∈ Q_j` with
`K_j.lim(p₁, τ) ∈ B(K_j.lim(p, τ), c d)`.

*Source.* Bamler II Theorem 9.21(a), metric line (`metric_tendsto`: `(ψ^j_k)^* g^k_τ → g^∞_τ`
in `C⁰(Q_j)`, uniformly for `τ ∈ [α_j, β_j]`); Bamler III `Cl_rrm_conv_pt` (a), l.4800–4804.

*Why true.* Put `δ = r₀/(2c)`. For large `k` (finitely many `j`), `toCarrier k` is an injective
local diffeomorphism (`eventually_embedding`) and `(ψ^j_k)^* g^k_τ ≥ c^{-2} g^∞_τ` on `Q_j` for
`τ ∈ [α_j, β_j]` (`metric_tendsto`, order `0`). A chain from `u` to `v` of length `< d` gives a
path in the stage slice of `g^k_τ`-length `< d` (charts of the regular part are local
isometries, `SliceEDistComparison`). While it stays in the open `ψ^j_k(B_{g^∞_τ}(p, r₀))`, its
pull-back has `g^∞_τ`-length `< c d ≤ r₀/2`, so stays in the compact
`cl B_{g^∞_τ}(p, c d) ⊆ Q_j`, whose image is closed; hence the path never leaves (exit
argument), `v = ψ^j_k(p₁)` with `d_{g^∞_τ}(p, p₁) < c d`, and the limit chart (a local
isometry) gives `K_j.lim(p₁, τ) ∈ B(K_j.lim(p, τ), c d)`.

*Size.* 180–250 lines (exit argument for chains of chart paths; `C⁰` metric comparison from
`metricDerivNormSupOn` at order `0`). -/
def RegularStarBoxSliceStepExitStatement : Prop :=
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
      ∀ r₀ : ℝ, 0 < r₀ → ∀ c : ℝ, 1 < c → ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ k in atTop, ∀ j, ∀ τ : ℝ, τ ∈ Icc (α j) (β j) →
        ∀ (hs : τ ∈ ((K j).chart k).openTimes) (hl : τ ∈ (K j).lim.times),
        ∀ p ∈ Q j, (∀ q : (K j).lim.Carrier,
          riemannianEDistOf (I := 𝓡 (K j).lim.dim) ((K j).lim.metric τ) p q <
            ENNReal.ofReal r₀ → q ∈ Q j) →
        ∀ (u v : (P (some (ms k))).flow.regularPart) (d : ℝ), 0 < d → d ≤ δ →
          (u : (P (some (ms k))).flow.SpaceTime) =
            ((K j).chart k).toSpaceTime ((K j).toCarrier k p, ⟨τ, hs.1⟩) →
          (regularSpacetime hS.ordConnected_times hIn hS.regularPartsCompatible'
            (some (ms k))).sliceEDist τ u v < ENNReal.ofReal d →
          ∃ p₁ ∈ Q j,
            (K j).lim.toSpaceTime (p₁, ⟨τ, hl⟩) ∈ regularSliceBall hS.ordConnected_times hIn
              hS.regularPartsCompatible' none ((K j).lim.toSpaceTime (p, ⟨τ, hl⟩)) (c * d) ∧
            (v : (P (some (ms k))).flow.SpaceTime) =
              ((K j).chart k).toSpaceTime ((K j).toCarrier k p₁, ⟨τ, hs.1⟩)

/-! ## The glue -/

/-- **(NL-1′) ⇐ (S-1) + (S-2).** Take `ε₀`, the room `r₀` of (S-1) and the step length `δ` of
(S-2) for `r₀` and `c`. For large `k`, (S-1) re-expresses `u` in a box `j` with room `r₀` and
limit counterpart in `B(x₀, ρ + ι)`; (S-2) moves to `v` in the same box with limit counterpart
in `B(K_j.lim(p, τ), c d)`; the triangle inequality `regularSliceBall_trans` gives
`B(x₀, ρ + c d + ι)`. -/
theorem regularStarBoxSliceLiftStepPrime_of_children
    (hreb : RegularStarBoxSliceStepRebaseStatement.{u})
    (hexit : RegularStarBoxSliceStepExitStatement.{u}) :
    RegularStarBoxSliceLiftStepStatement'.{u} := by
  intro _hlad _htr I P A C W H hS hIn z θ hθ ha hb s' hs' hs'θ hun hcurv hsub s'' s₁ hs'' hs''₁
    hs₁ ms hms m K Q α β hQ hαβ himg hcov
  obtain ⟨ε₀, hε₀, r₀, hr₀, h1⟩ := hreb P C W H hS hIn z θ hθ ha hb s' hs' hs'θ hun hcurv hsub
    s'' s₁ hs'' hs''₁ hs₁ ms hms m K Q α β hQ hαβ himg hcov
  refine ⟨ε₀, hε₀, fun ε hε hεε₀ c hc => ?_⟩
  obtain ⟨δ, hδ, h2⟩ := hexit P C W H hS hIn z θ hθ ha hb s' hs' hs'θ hun hcurv hsub
    s'' s₁ hs'' hs''₁ hs₁ ms hms m K Q α β hQ hαβ himg hcov r₀ hr₀ c hc
  refine ⟨δ, hδ, fun ι hι => ?_⟩
  filter_upwards [h1 ε hε hεε₀ ι hι, h2] with k hk1 hk2
  intro τ x₀ hx₀ ρ hρ u v d hd hdδ huv hu
  obtain ⟨j, p, hp, hτ, hs, hl, hmem, hueq, hroom⟩ := hk1 τ x₀ hx₀ ρ hρ u hu
  obtain ⟨p₁, hp₁, hmem₁, hveq⟩ := hk2 j τ hτ hs hl p hp hroom u v d hd hdδ hueq huv
  refine ⟨j, p₁, hp₁, hτ, hs, hl, ?_, hveq⟩
  have h := regularSliceBall_trans hmem hmem₁
  rwa [show ρ + ι + c * d = ρ + c * d + ι by ring] at h

/-- **(T-a) proved**: `regularStarBoxTubeLadder_of_lebesgue_closureCapture` with (L-1)
`regularStarBoxLebesgue` (J421) and (L-2) `regularStarBoxClosureCapture` (J425). -/
theorem regularStarBoxTubeLadder : RegularStarBoxTubeLadderStatement.{u} :=
  regularStarBoxTubeLadder_of_lebesgue_closureCapture regularStarBoxLebesgue
    regularStarBoxClosureCapture

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]

/-- **B1-iii over (S-1), (S-2), (ii-b)**: `nashRowLimitCurvatureRadiusFloor'_of_sliceLiftStepPrime`
with (NL-1′) from `regularStarBoxSliceLiftStepPrime_of_children` and (T-a) proved. -/
theorem nashRowLimitCurvatureRadiusFloor'_of_sliceStepChildren
    (hreb : RegularStarBoxSliceStepRebaseStatement.{u})
    (hexit : RegularStarBoxSliceStepExitStatement.{u})
    (hB : RegularParabolicBallSliceDepthStatement.{u}) :
    NashRowLimitCurvatureRadiusFloorStatement'.{u} E :=
  nashRowLimitCurvatureRadiusFloor'_of_sliceLiftStepPrime
    (regularStarBoxSliceLiftStepPrime_of_children hreb hexit) hB regularStarBoxTubeLadder

end RicciFlow.Bamler.Structure
