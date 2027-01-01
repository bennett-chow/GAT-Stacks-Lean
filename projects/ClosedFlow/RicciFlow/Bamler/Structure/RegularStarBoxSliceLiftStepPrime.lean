/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RegularStarBoxSliceLiftBaseProof
import RicciFlow.Bamler.Structure.RegularStarBoxLadderTransitionProof

/-! # (NL-1′) one-box slice lift with an additive transition slack, and the (ii-a) glue

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Cl_rrm_conv_pt` (a) (l.4800–4804), citing
Bamler II (arXiv:2008.09298v2), Theorem 9.21(c) and Claim 9.21.1.

## (NL-1) is false as stated (J416, checked here against the binders)

`RegularStarBoxSliceLiftStepStatement` (`RegularStarBoxSliceLiftNearSplit.lean`) quantifies over
all atlas members `K : Fin m → ConvergenceChart …`. Its fields (`eventually_embedding`,
`metric_tendsto`, `converges_iff`, `conjugate_tendsto`) all survive replacing `ψ_k` by
`ψ_k` followed by a translation by `η_k → 0`. Toy: constant static flat `ℝⁿ` flows, identity
correspondence, `τ = t(z)`, `x₀ = z`. Box 1 is the identity chart on a closed ball `Q₁` of radius
`R₁ ∈ (s₁, s')`, box 0 the closed ball `Q₀` of radius `R₀ < s''` with `ψ⁰_k = (· + η_k n̂)`,
`η_k = 1/k`, and time intervals inside `(t(z) - s'², t(z) + s'²)`, box 1's covering
`P(z; s₁)`. Fix `ε ≤ ε₀`, `c > 1`, any `δ`, any `k`; put `d = min δ (η_k/(2c))`, take `p ∈ ∂Q₀`
in direction `n̂`, `ρ = R₀ + d/2 ≤ s'' + ε`, `u = p + η_k n̂` (box-0 lift `p ∈ B(z, ρ)`),
`v = u + (d/2) n̂` (`d_τ(u, v) = d/2 < d`). Then `v - η_k n̂ ∉ Q₀`, so `v` has no box-0 lift,
and its only box-1 lift is `v` itself with `|v - z| = R₀ + η_k + d/2 > ρ + c d` as `c d ≤ η_k/2`.
This fails for every `k`, so `∀ᶠ k` fails; (T-a) and (T-b) are hypotheses of (NL-1) that hold
(T-b by `regularStarBoxLadderTransition`). **Verdict: the counterexample matches the binders;
(NL-1) is false.** The cause: the stage box-transition error is fixed for given `k` while
`c d → 0`.

## (NL-1′) and the glue

`RegularStarBoxSliceLiftStepStatement'` adds `∀ ι > 0` after `∃ δ` and before `∀ᶠ k`, and the
conclusion radius becomes `ρ + c d + ι` (`ι` absorbs the uniform transition error, which tends to
`0` with `k`). The toy no longer refutes it: for `k` with `η_k < ι`,
`|v - z| = R₀ + η_k + d/2 < ρ + c d + ι`.

Since steps of `sliceEDist_chain_induction` can be arbitrarily short, it does not count steps;
`sliceEDist_chain_fixedStep` chains steps of the fixed length `δ'`, each adding `e = c δ' + ι`
to the radius, along `N = ⌈s''/δ'⌉` steps (approximate midpoints, (d1-mid)).

Main results:
* `sliceEDist_chain_fixedStep` : the fixed-step chaining (generic);
* `regularStarBoxSliceLiftNear_of_children'` : (ii-a) ⇐ (NL-0) + (NL-1′) + (T-a) + (T-b);
* `regularStarBoxSliceLiftNear_of_stepPrime` : (ii-a) ⇐ (NL-1′) + (T-a) ((NL-0), (T-b) proved);
* `nashRowLimitCurvatureRadiusFloor'_of_sliceLiftNearChildren'` :
  B1-iii ⇐ (NL-0) + (NL-1′) + (ii-b) + (T-a) + (T-b);
* `nashRowLimitCurvatureRadiusFloor'_of_sliceLiftStepPrime` : B1-iii ⇐ (NL-1′) + (ii-b) + (T-a).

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

/-! ## Fixed-step chaining, proved -/

section Chain

variable {J : Set ℝ} {𝓜 : Type u} [TopologicalSpace 𝓜] (𝓢 : RicciFlowSpacetime J 𝓜)

/-- **Chaining with a step count.** If a predicate `L` on points with a radius is carried along
every slice step of length `< δ` (radius `r ↦ r + e`, while `r + e ≤ B`), then from `L u r`,
`r + N e ≤ B` and `d_t(u, v) < N δ` we get `L v (r + N e)`. Induction on `N`, splitting
`d_t(u, v) < δ + N δ` at an approximate midpoint (d1-mid). -/
theorem sliceEDist_chain_fixedStep {t δ e B : ℝ} (hδ : 0 < δ) (he : 0 ≤ e)
    {L : 𝓜 → ℝ → Prop}
    (hstep : ∀ u v r, L u r → r + e ≤ B →
      𝓢.sliceEDist t u v < ENNReal.ofReal δ → L v (r + e)) :
    ∀ (N : ℕ) (u v : 𝓜) (r : ℝ), L u r → r + N * e ≤ B →
      𝓢.sliceEDist t u v < ENNReal.ofReal (N * δ) → L v (r + N * e) := by
  intro N
  induction N with
  | zero =>
    intro u v r _ _ h
    rw [Nat.cast_zero, zero_mul, ENNReal.ofReal_zero] at h
    exact absurd h ENNReal.not_lt_zero
  | succ N ih =>
    intro u v r hu hB h
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · rw [Nat.cast_one, one_mul] at hB h ⊢
      exact hstep u v r hu hB h
    · have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 hN
      have hsplit : ENNReal.ofReal (((N + 1 : ℕ) : ℝ) * δ) =
          ENNReal.ofReal δ + ENNReal.ofReal (N * δ) := by
        rw [← ENNReal.ofReal_add hδ.le (by positivity)]
        push_cast
        ring_nf
      rw [hsplit] at h
      obtain ⟨q, hq₁, hq₂⟩ := exists_sliceEDist_lt_lt_of_lt_add 𝓢 (ENNReal.ofReal_pos.2 hδ)
        (ENNReal.ofReal_pos.2 (by positivity)) h
      push_cast at hB ⊢
      have hNe : 0 ≤ (N : ℝ) * e := by positivity
      have hv := ih q v (r + e) (hstep u q r hu (by linarith) hq₁) (by linarith) hq₂
      have hr : r + e + N * e = r + (N + 1) * e := by ring
      rwa [hr] at hv

end Chain

/-! ## (NL-1′) -/

/-- **(NL-1′) One-box path lift with length control and an additive transition slack.** As
(NL-1) `RegularStarBoxSliceLiftStepStatement`, with `∀ ι > 0` after the step length `δ` and
before `∀ᶠ k`, and conclusion radius `ρ + c d + ι`: assume the Lebesgue ladder (T-a)
`RegularStarBoxTubeLadderStatement` and the stage box transition (T-b)
`RegularStarBoxLadderTransitionStatement`. With the hypotheses of (ii-a) (without `X'`): there
is `ε₀ > 0` such that for `0 < ε ≤ ε₀` and every `c > 1` there is a step length `δ > 0` with:
for every `ι > 0` and large `k`, every stage time `τ`, `x₀ ∈ P(z; ε)` and `ρ ≤ s'' + ε`, if a
regular stage point `u` is a stage chart point `(K_j.chart k)(ψ(p), τ)` of a box (`p ∈ Q_j`,
`τ ∈ [α_j, β_j]` a relatively interior stage time) with `K_j.lim(p, τ) ∈ B(x₀, ρ)`, and
`d_τ(u, v) < d ≤ δ` in the stage regular part, then `v` is such a stage chart point
`(K_{j₁}.chart k)(ψ(p₁), τ)` with `K_{j₁}.lim(p₁, τ) ∈ B(x₀, ρ + c d + ι)`.

*Source.* Bamler III `Cl_rrm_conv_pt` (a), l.4800–4804; Bamler II Theorem 9.21(c)
(`metric_tendsto`: `(ψ^j_k)^* g^{ms k}_τ → g^∞_τ` in `C⁰`, uniformly on the compact `Q_j`) and
Claim 9.21.1 (`TransitionsTendstoId`; here through (T-b)).

*Why true.* As for (NL-1) (Lebesgue number `3δ` of the box cover of the compact tube of (T-a),
`c`-bi-Lipschitz comparison of the pulled-back stage metric on a limit `2δ`-ball inside a box
`j₁`, exit argument for chains of length `< d ≤ δ`), except that re-expressing `u` in box `j₁`
by (T-b) moves its limit counterpart by the stage transition error; that error is `< ι/2` for
large `k`, uniformly on the compact tube, and is absorbed by `ι`. The toy refuting (NL-1) (box 0
translated by `η_k`) satisfies (NL-1′) once `η_k < ι`.

*Size.* 220–280 lines. -/
def RegularStarBoxSliceLiftStepStatement' : Prop :=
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
      ∀ ι : ℝ, 0 < ι →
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
                hS.regularPartsCompatible' none x₀ (ρ + c * d + ι) ∧
              (v : (P (some (ms k))).flow.SpaceTime) =
                ((K j).chart k).toSpaceTime ((K j).toCarrier k p, ⟨τ, hs.1⟩)

/-! ## The glue -/

/-- **(ii-a) ⇐ (NL-0) + (NL-1′) + (T-a) + (T-b).** Put `ε' = min ε ε₀`,
`c = 1 + ε'/(8 s'')`, take the step length `δ` of (NL-1′), shrink it to
`δ' = min δ (ε'/(8c))`, and put `N = ⌈s''/δ'⌉`, `ι = ε'/(8(N + 1))`. For large `k`, (NL-0)
writes `X'_{ms k}` as a box chart point with limit counterpart `x₀ ∈ P(z; ε')`, lifted into
`B(x₀, ε'/2)`. Chaining `N` steps of length `δ'` (`sliceEDist_chain_fixedStep`) along
`d_{t_k}(X'_{ms k}, y) < s'' ≤ N δ'` lifts `y` into `B(x₀, ε'/2 + N (c δ' + ι))`, and
`ε'/2 + c N δ' + N ι < ε'/2 + (s'' + ε'/8) + ε'/8 + ε'/8 < s'' + ε`. -/
theorem regularStarBoxSliceLiftNear_of_children'
    (hbase : RegularStarBoxSliceLiftBaseStatement.{u})
    (hstep : RegularStarBoxSliceLiftStepStatement'.{u})
    (hlad : RegularStarBoxTubeLadderStatement.{u})
    (htr : RegularStarBoxLadderTransitionStatement.{u}) :
    RegularStarBoxSliceLiftNearStatement.{u} := by
  intro I P A C W H hS hIn z θ hθ ha hb s' hs' hs'θ hun hcurv hsub X' hX' s'' s₁ hs'' hs''₁ hs₁
    ms hms m K Q α β hQ hαβ himg hcov ε hε
  obtain ⟨ε₀, hε₀, hst⟩ := hstep hlad htr P C W H hS hIn z θ hθ ha hb s' hs' hs'θ hun hcurv hsub
    s'' s₁ hs'' hs''₁ hs₁ ms hms m K Q α β hQ hαβ himg hcov
  set ε' := min ε ε₀ with hε'def
  have hε' : 0 < ε' := lt_min hε hε₀
  have hε'ε : ε' ≤ ε := min_le_left _ _
  set c : ℝ := 1 + ε' / (8 * s'') with hcdef
  have hq : 0 < ε' / (8 * s'') := by positivity
  have hc1 : 1 < c := by linarith
  have hc0 : 0 < c := by linarith
  have hcs : c * s'' = s'' + ε' / 8 := by
    rw [hcdef]
    field_simp
  obtain ⟨δ, hδ, hev⟩ := hst ε' hε' (min_le_right _ _) c hc1
  set δ' : ℝ := min δ (ε' / (8 * c)) with hδ'def
  have hδ' : 0 < δ' := lt_min hδ (by positivity)
  have hδ'δ : δ' ≤ δ := min_le_left _ _
  have hcδ' : c * δ' ≤ ε' / 8 := by
    have h1 : δ' ≤ ε' / (8 * c) := min_le_right _ _
    calc c * δ' ≤ c * (ε' / (8 * c)) := by gcongr
      _ = ε' / 8 := by field_simp
  set N : ℕ := ⌈s'' / δ'⌉₊ with hNdef
  have hN : s'' ≤ (N : ℝ) * δ' := (div_le_iff₀ hδ').1 (Nat.le_ceil _)
  have hN' : (N : ℝ) * δ' < s'' + δ' := by
    have h2 : (N : ℝ) < s'' / δ' + 1 := Nat.ceil_lt_add_one (div_nonneg hs''.le hδ'.le)
    calc (N : ℝ) * δ' < (s'' / δ' + 1) * δ' := by gcongr
      _ = s'' + δ' := by field_simp
  set ι : ℝ := ε' / (8 * ((N : ℝ) + 1)) with hιdef
  have hι : 0 < ι := by positivity
  have hNι : (N : ℝ) * ι ≤ ε' / 8 := by
    have h3 : ε' / 8 - (N : ℝ) * ι = ι := by
      rw [hιdef]
      field_simp
      ring
    linarith
  set e : ℝ := c * δ' + ι with hedef
  have he : 0 ≤ e := by positivity
  have hNe : ε' / 2 + (N : ℝ) * e < s'' + ε' := by
    have h4 : c * ((N : ℝ) * δ') < c * (s'' + δ') := mul_lt_mul_of_pos_left hN' hc0
    have h5 : (N : ℝ) * e = c * ((N : ℝ) * δ') + (N : ℝ) * ι := by rw [hedef]; ring
    nlinarith
  filter_upwards [hbase P C W H hS hIn z θ hθ ha hb s' hs' hs'θ hun hcurv hsub X' hX' s'' s₁ hs''
    hs''₁ hs₁ ms hms m K Q α β hQ hαβ himg hcov ε' hε', hev ι hι] with k hk hk'
  intro hX y hy
  obtain ⟨j₀, p₀, hp₀, hτ₀, hs₀, hl₀, hx₀, hXeq⟩ := hk hX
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
  let L : (P (some (ms k))).flow.regularPart → ℝ → Prop := fun u r =>
    ∃ j, ∃ p ∈ Q j, ((X' (ms k)).time : ℝ) ∈ Icc (α j) (β j) ∧
      ∃ hs : ((X' (ms k)).time : ℝ) ∈ ((K j).chart k).openTimes,
      ∃ hl : ((X' (ms k)).time : ℝ) ∈ (K j).lim.times,
        (K j).lim.toSpaceTime (p, ⟨_, hl⟩) ∈ regularSliceBall hS.ordConnected_times hIn
          hS.regularPartsCompatible' none x₀ r ∧
        (u : (P (some (ms k))).flow.SpaceTime) =
          ((K j).chart k).toSpaceTime ((K j).toCarrier k p, ⟨_, hs.1⟩)
  have hL0 : L ⟨X' (ms k), hX⟩ (ε' / 2) :=
    ⟨j₀, p₀, hp₀, hτ₀, hs₀, hl₀, mem_regularSliceBall_self hx₀reg (by positivity), hXeq⟩
  have hstepL : ∀ u v r, L u r → r + e ≤ s'' + ε' →
      (regularSpacetime hS.ordConnected_times hIn hS.regularPartsCompatible'
        (some (ms k))).sliceEDist ((X' (ms k)).time : ℝ) u v < ENNReal.ofReal δ' →
      L v (r + e) := by
    intro u v r hu hr huv
    obtain ⟨j, p, hp, hτj, hs, hl, hmem, hv⟩ :=
      hk' _ x₀ hx₀ r (by linarith) u v δ' hδ' hδ'δ huv hu
    exact ⟨j, p, hp, hτj, hs, hl,
      regularSliceBall_mono _ (le_of_eq (by rw [hedef]; ring)) hmem, hv⟩
  have hyN : (regularSpacetime hS.ordConnected_times hIn hS.regularPartsCompatible'
      (some (ms k))).sliceEDist ((X' (ms k)).time : ℝ) ⟨X' (ms k), hX⟩ y <
      ENNReal.ofReal ((N : ℝ) * δ') :=
    lt_of_lt_of_le hy.2 (ENNReal.ofReal_le_ofReal hN)
  obtain ⟨j, p, hp, hτj, hs, hl, hmem, hyeq⟩ := sliceEDist_chain_fixedStep
    (regularSpacetime hS.ordConnected_times hIn hS.regularPartsCompatible' (some (ms k))) hδ' he
    hstepL N ⟨X' (ms k), hX⟩ y (ε' / 2) hL0 hNe.le hyN
  exact ⟨j, p, hp, hτj, hs, hl, ⟨x₀, hPmono hx₀, regularSliceBall_mono _ (by linarith) hmem⟩,
    hyeq⟩

/-- **(ii-a) over (NL-1′) and (T-a)**: `regularStarBoxSliceLiftNear_of_children'` with (NL-0)
`regularStarBoxSliceLiftBase` (J415) and (T-b) `regularStarBoxLadderTransition` (J409)
proved. -/
theorem regularStarBoxSliceLiftNear_of_stepPrime
    (hstep : RegularStarBoxSliceLiftStepStatement'.{u})
    (hlad : RegularStarBoxTubeLadderStatement.{u}) :
    RegularStarBoxSliceLiftNearStatement.{u} :=
  regularStarBoxSliceLiftNear_of_children' regularStarBoxSliceLiftBase hstep hlad
    regularStarBoxLadderTransition

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]

/-- **B1-iii over (NL-0), (NL-1′), (ii-b), (T-a), (T-b)**:
`nashRowLimitCurvatureRadiusFloor'_of_sliceChildren_ladderChildren` with (ii-a) from
`regularStarBoxSliceLiftNear_of_children'`. -/
theorem nashRowLimitCurvatureRadiusFloor'_of_sliceLiftNearChildren'
    (hbase : RegularStarBoxSliceLiftBaseStatement.{u})
    (hstep : RegularStarBoxSliceLiftStepStatement'.{u})
    (hB : RegularParabolicBallSliceDepthStatement.{u})
    (hlad : RegularStarBoxTubeLadderStatement.{u})
    (htr : RegularStarBoxLadderTransitionStatement.{u}) :
    NashRowLimitCurvatureRadiusFloorStatement'.{u} E :=
  nashRowLimitCurvatureRadiusFloor'_of_sliceChildren_ladderChildren
    (regularStarBoxSliceLiftNear_of_children' hbase hstep hlad htr) hB hlad htr

/-- **B1-iii over (NL-1′), (ii-b), (T-a)**: (NL-0) and (T-b) proved. -/
theorem nashRowLimitCurvatureRadiusFloor'_of_sliceLiftStepPrime
    (hstep : RegularStarBoxSliceLiftStepStatement'.{u})
    (hB : RegularParabolicBallSliceDepthStatement.{u})
    (hlad : RegularStarBoxTubeLadderStatement.{u}) :
    NashRowLimitCurvatureRadiusFloorStatement'.{u} E :=
  nashRowLimitCurvatureRadiusFloor'_of_sliceLiftNearChildren' regularStarBoxSliceLiftBase hstep hB
    hlad regularStarBoxLadderTransition

end RicciFlow.Bamler.Structure
