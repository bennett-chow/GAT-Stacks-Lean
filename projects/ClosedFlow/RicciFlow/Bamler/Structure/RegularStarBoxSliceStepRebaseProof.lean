/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RegularStarBoxSliceLiftStepPrimeSplit
import RicciFlow.Bamler.Structure.RegularStarBoxLadderTransitionProof

/-! # (S-1) rebase into a box with room: the stage step, over one limit-level child

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Cl_rrm_conv_pt` (a) (l.4800–4806),
citing Bamler II (arXiv:2008.09298v2), Theorem 9.21(c) and Claim 9.21.1. This file reduces
(S-1) `RegularStarBoxSliceStepRebaseStatement` (`RegularStarBoxSliceLiftStepPrimeSplit.lean`)
to one statement about the limit flow alone.

* (R-a) `RegularStarBoxRebaseRoomStatement` (limit only, open): there are `ε₀ > 0` and a room
  radius `r₀ > 0` such that for every `ι > 0`, every box parameter `(p, τ)` in the closure of
  the parameter set `S_j = {(p, τ) : p ∈ Q_j, τ ∈ [α_j, β_j], K_j.lim(p, τ) ∈ B(x₀, s'' + ε₀)
  for some x₀ ∈ P(z; ε₀)}` is re-expressed in a box `j₁`, `K_j.lim(p, τ) = K_{j₁}.lim(q, τ)`,
  robustly: neighbourhoods `U ∋ q` and `V ∋ (p, τ)` such that for `q' ∈ U` and box parameters
  `(p', τ') ∈ V` of `j`, `q' ∈ Q_{j₁}`, `τ' ∈ [α_{j₁}, β_{j₁}]`,
  `K_{j₁}.lim(q', τ') ∈ B(K_j.lim(p', τ'), ι)` and `B_{g^∞_{τ'}}(q', r₀) ⊆ Q_{j₁}`.
* `convergenceChart_eventually_rebase_of_robust` (proved): Claim 9.21.1 over a compact
  parameter set for an arbitrary robust limit property `G` (contradiction, a convergent
  subsequence in `Q_j × [α_j, β_j]`, `converges_iff` twice), as in J409's
  `regularStarBoxLadderTransition_level`.
* `regularStarBoxSliceStepRebase_of_room`: (S-1) ⇐ (R-a), with (T-c)
  `ConvergenceChart.eventually_mem_openTimes_chart` for the stage open times and
  `regularSliceBall_trans` for `B(x₀, ρ + ι)`.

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

section Balls

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)}
  {hI : ∀ o, (P o).times.OrdConnected} {hIn : ∀ o, (P o).times.Nontrivial}
  {hcompat : RegularPartsCompatible P}

/-- **Points of `P(x; r)` lie in the time window `|t - t(x)| ≤ r²`.** -/
theorem regularParabolicBall_time_abs_le {o : Option ℕ} {x y : (P o).flow.SpaceTime} {r : ℝ}
    (hy : y ∈ regularParabolicBall hI hIn hcompat o x r) :
    |(y.time : ℝ) - x.time| ≤ r ^ 2 := by
  unfold regularParabolicBall at hy
  split_ifs at hy with hx
  · obtain ⟨w, hw, rfl⟩ := hy
    obtain ⟨v, -, t', ht', hsurv⟩ := (regularSpacetime hI hIn hcompat o).mem_parabolicNbhd.1 hw
    have h1 : ((w : (P o).flow.SpaceTime).time : ℝ) = t' := hsurv.time_eq
    have h2 : t' ≤ (x.time : ℝ) + r ^ 2 := ht'.2
    have h3 : (x.time : ℝ) - r ^ 2 ≤ t' := ht'.1
    rw [h1, abs_le]
    constructor <;> linarith
  · exact absurd hy (notMem_empty y)

/-- **Regular slice balls grow with the radius.** -/
theorem regularSliceBall_mono {o : Option ℕ} (x : (P o).flow.SpaceTime) {r r' : ℝ}
    (hle : r' ≤ r) :
    regularSliceBall hI hIn hcompat o x r' ⊆ regularSliceBall hI hIn hcompat o x r := by
  unfold regularSliceBall
  split_ifs with hx
  · exact image_mono fun w hw => (regularSpacetime hI hIn hcompat o).sliceBall_mono _ hle hw
  · exact subset_rfl

end Balls

/-! ## Claim 9.21.1 over a compact parameter set, for a robust limit property -/

/-- **The stage rebase for one box and a robust limit property.** Let `S` be a set of box
parameters of `K_j` inside `Q_j × [α_j, β_j]` (`Q_j` compact) and `G j₁ q' x` a property of a
point `q'` of box `j₁` and a parameter `x` of box `j`. If every closure point `(p, τ)` of `S` is
re-expressed in a box `j₁`, `K_j.lim(p, τ) = K_{j₁}.lim(q, τ)`, with `G j₁ q' x` for all `q'`
near `q` and all `x ∈ S` near `(p, τ)`, then eventually in `k` every stage chart point
`(K_j.chart k)(ψ^j_k(x.1), x.2)`, `x ∈ S`, equals `(K_{j₁}.chart k)(ψ^{j₁}_k(p₁), x.2)` for
some `j₁` and `p₁` with `G j₁ p₁ x`. By contradiction: a convergent subsequence of failing
parameters in the compact `Q_j × [α_j, β_j]`, and `converges_iff` of `K_j` (`⇐`) and of
`K_{j₁}` (`⇒`) along it (`convergesIff_transfer`). -/
theorem convergenceChart_eventually_rebase_of_robust {I : Option ℕ → Set ℝ}
    {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (P o).flow) A} {W : Set ℝ}
    {ms : ℕ → ℕ} {m : ℕ}
    (K : Fin m → ConvergenceChart (fun o => P (o.map ms)) (C.reindex (Option.map ms)) W)
    (Q : ∀ j, Set (K j).lim.Carrier) (α β : Fin m → ℝ) (j : Fin m) (hQ : IsCompact (Q j))
    (S : Set ((K j).lim.Carrier × ℝ))
    (hSsub : ∀ x ∈ S, x.1 ∈ Q j ∧ x.2 ∈ Icc (α j) (β j) ∧ x.2 ∈ (K j).lim.times)
    (G : ∀ j₁, (K j₁).lim.Carrier → (K j).lim.Carrier × ℝ → Prop)
    (hrob : ∀ (p : (K j).lim.Carrier) (τ : ℝ), (p, τ) ∈ closure S →
      ∃ j₁, ∃ q : (K j₁).lim.Carrier, ∃ (hl : τ ∈ (K j).lim.times)
        (hl₁ : τ ∈ (K j₁).lim.times),
        (K j).lim.toSpaceTime (p, ⟨τ, hl⟩) = (K j₁).lim.toSpaceTime (q, ⟨τ, hl₁⟩) ∧
        ∃ U ∈ 𝓝 q, ∃ V ∈ 𝓝 (p, τ), ∀ q' ∈ U, ∀ x ∈ V, x ∈ S → G j₁ q' x) :
    ∀ᶠ k in atTop, ∀ x ∈ S, ∀ hs : x.2 ∈ ((K j).chart k).times,
      ∃ j₁, ∃ p₁ : (K j₁).lim.Carrier, ∃ hs₁ : x.2 ∈ ((K j₁).chart k).times,
        ((K j).chart k).toSpaceTime ((K j).toCarrier k x.1, ⟨x.2, hs⟩) =
          ((K j₁).chart k).toSpaceTime ((K j₁).toCarrier k p₁, ⟨x.2, hs₁⟩) ∧ G j₁ p₁ x := by
  by_contra hcon
  rw [not_eventually] at hcon
  obtain ⟨φ, hφ, hbad⟩ := extraction_of_frequently_atTop hcon
  -- a failing stage parameter for every stage of the subsequence `φ`
  have hbad' : ∀ n, ∃ x ∈ S, ∃ hs : x.2 ∈ ((K j).chart (φ n)).times,
      ¬∃ j₁, ∃ p₁ : (K j₁).lim.Carrier, ∃ hs₁ : x.2 ∈ ((K j₁).chart (φ n)).times,
        ((K j).chart (φ n)).toSpaceTime ((K j).toCarrier (φ n) x.1, ⟨x.2, hs⟩) =
          ((K j₁).chart (φ n)).toSpaceTime ((K j₁).toCarrier (φ n) p₁, ⟨x.2, hs₁⟩) ∧
          G j₁ p₁ x := by
    intro n
    by_contra hno
    exact hbad n fun x hx hs => by_contra fun hfail => hno ⟨x, hx, hs, hfail⟩
  choose xs hxS hss hfails using hbad'
  -- a convergent further subsequence `ψ` in the compact `Q_j × [α_j, β_j]`
  have : SecondCountableTopology (K j).lim.Carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin (K j).lim.dim)) _
  obtain ⟨⟨p, τ⟩, -, ψ, hψ, hlim⟩ := (hQ.prod (isCompact_Icc (a := α j) (b := β j))).tendsto_subseq
    (x := xs) fun n => ⟨(hSsub _ (hxS n)).1, (hSsub _ (hxS n)).2.1⟩
  have hcl : (p, τ) ∈ closure S :=
    mem_closure_of_tendsto hlim (Eventually.of_forall fun n => hxS (ψ n))
  -- the robust box `j₁` at the limit parameter
  obtain ⟨j₁, q, hl, hl₁, heq, U, hU, V, hV, hG⟩ := hrob p τ hcl
  have hκ : StrictMono (φ ∘ ψ) := hφ.comp hψ
  let ys : ∀ n, (P (some (ms (φ (ψ n))))).flow.SpaceTime := fun n =>
    ((K j).chart (φ (ψ n))).toSpaceTime
      ((K j).toCarrier (φ (ψ n)) (xs (ψ n)).1, ⟨(xs (ψ n)).2, hss (ψ n)⟩)
  -- `converges_iff` of `K_j` (`⇐`) and of `K_{j₁}` (`⇒`) along `φ ∘ ψ`
  obtain ⟨qs, hqs, hqlim⟩ := convergesIff_transfer ((K j).converges_iff _ hκ)
    ((K j₁).converges_iff _ hκ) heq ys (fun n => xs (ψ n))
    (Eventually.of_forall fun n => ⟨hss (ψ n), (hSsub _ (hxS (ψ n))).2.2, rfl⟩) hlim
  have hq1 : Tendsto (fun n => (qs n).1) atTop (𝓝 q) := (continuous_fst.tendsto _).comp hqlim
  have hev : ∀ᶠ n in atTop, (qs n).1 ∈ U ∧ xs (ψ n) ∈ V :=
    (hq1.eventually_mem hU).and (hlim.eventually_mem hV)
  obtain ⟨n, ⟨h2, -, hx⟩, hqU, hxV⟩ := (hqs.and hev).exists
  -- the chart point of `K_{j₁}` carries the time of `xs (ψ n)`
  have htime : (qs n).2 = (xs (ψ n)).2 :=
    congrArg (fun x : (P (some (ms (φ (ψ n))))).flow.SpaceTime => (x.time : ℝ)) hx
  exact hfails (ψ n) ⟨j₁, (qs n).1, htime ▸ h2,
    hx.symm.trans (regularChart_toSpaceTime_time_congr _ _ htime h2 _),
    hG _ hqU _ hxV (hxS (ψ n))⟩

/-! ## The limit-level child -/

/-- **(R-a) A robust room cover of the rebase parameters (limit only).** With the hypotheses
of (S-1): there are `ε₀ > 0` and a room radius `r₀ > 0` such that for every `ι > 0`, every box
`j` and every `(p, τ)` in the closure (in `Carrier × ℝ`) of
`S_j = {(p, τ) : p ∈ Q_j, τ ∈ [α_j, β_j], K_j.lim(p, τ) ∈ B(x₀, s'' + ε₀), x₀ ∈ P(z; ε₀)}`
there are a box `j₁` and `q` with `K_j.lim(p, τ) = K_{j₁}.lim(q, τ)`, and neighbourhoods
`U ∋ q`, `V ∋ (p, τ)` such that for `q' ∈ U` and `(p', τ') ∈ V` with `p' ∈ Q_j`,
`τ' ∈ [α_j, β_j]`: `q' ∈ Q_{j₁}`, `τ' ∈ [α_{j₁}, β_{j₁}]`,
`K_{j₁}.lim(q', τ') ∈ B(K_j.lim(p', τ'), ι)` (slice ball of `ℛ^∞_{τ'}`) and
`B_{g^∞_{τ'}}(q', r₀) ⊆ Q_{j₁}`.

*Source.* Bamler III `Cl_rrm_conv_pt` (a), l.4800–4806 (the boxes cover a compact tube);
journal Definitions 9.2, 9.6 (`parabolicBall`, `IsUnscathed`).

*Why true.* (1) Capture: for `ε₀` small, `B(x₀, s'' + ε₀) ⊆ P(z; ρ*)`, `ρ* = (s'' + s₁)/2`, for
every `x₀ ∈ P(z; ε₀)` (`|t(x₀) - t(z)| ≤ ε₀²`; pull a short slice path back along worldlines to
`t(z)`: under `RegularCurvatureBound` on the unscathed `P(z; s')` lengths distort by
`e^{C ε₀²/s'²}`, and an exit argument keeps it in `B(z, s')`), so closure points of `S_j` map
into the compact tube `L` of J421 inside `P(z; s₁)` (`regularStarBoxClosureCapture`).
(2) Lebesgue room: by `hcov` each `x ∈ L` is `K_{j₁}.lim(q, t)` with `q ∈ int Q_{j₁}`,
`t ∈ (α_{j₁}, β_{j₁})`; the room `sup {r : B_{g^∞_t}(q, r) ⊆ Q_{j₁}}` is positive and lower
semicontinuous along `L` (`g^∞` continuous in `t`; exit argument on the compact `Q_{j₁}`), so it
is `≥ 3 r₀` on `L`, with a time margin (`regularStarBoxLebesgue`). (3) Local continuity: the
open embedding `K_{j₁}.lim` writes `K_j.lim(p', τ') = K_{j₁}.lim(q'', τ')` with `q'' → q` as
`(p', τ') → (p, τ)`; the slice distance of `K_{j₁}.lim(q', τ')` and `K_{j₁}.lim(q'', τ')` is at
most the `g^∞_{τ'}`-length of a short coordinate segment, `< ι` near `q`; and
`B_{g^∞_{τ'}}(q', r₀) ⊆ B_{g^∞_τ}(q, 3 r₀) ⊆ Q_{j₁}` for `(q', τ')` near `(q, τ)` (`C⁰`
comparison of `g^∞_{τ'}` and `g^∞_τ` on the compact `Q_{j₁}`, exit argument).

*Size.* 300–420 lines; natural split (1) capture (~120), (2) Lebesgue room (~150), (3) local
continuity (~120). -/
def RegularStarBoxRebaseRoomStatement : Prop :=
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
      ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ ι : ℝ, 0 < ι →
      ∀ (j : Fin m) (p : (K j).lim.Carrier) (τ : ℝ),
        (p, τ) ∈ closure {x : (K j).lim.Carrier × ℝ | x.1 ∈ Q j ∧ x.2 ∈ Icc (α j) (β j) ∧
          ∃ hl : x.2 ∈ (K j).lim.times, ∃ x₀ ∈ regularParabolicBall hS.ordConnected_times hIn
            hS.regularPartsCompatible' none z ε₀,
            (K j).lim.toSpaceTime (x.1, ⟨x.2, hl⟩) ∈ regularSliceBall hS.ordConnected_times hIn
              hS.regularPartsCompatible' none x₀ (s'' + ε₀)} →
        ∃ j₁, ∃ q : (K j₁).lim.Carrier, ∃ (hl : τ ∈ (K j).lim.times)
          (hl₁ : τ ∈ (K j₁).lim.times),
          (K j).lim.toSpaceTime (p, ⟨τ, hl⟩) = (K j₁).lim.toSpaceTime (q, ⟨τ, hl₁⟩) ∧
          ∃ U ∈ 𝓝 q, ∃ V ∈ 𝓝 (p, τ), ∀ q' ∈ U, ∀ x ∈ V, x.1 ∈ Q j → x.2 ∈ Icc (α j) (β j) →
            ∀ hl' : x.2 ∈ (K j).lim.times,
            q' ∈ Q j₁ ∧ x.2 ∈ Icc (α j₁) (β j₁) ∧ ∃ hl₁' : x.2 ∈ (K j₁).lim.times,
              (K j₁).lim.toSpaceTime (q', ⟨x.2, hl₁'⟩) ∈ regularSliceBall hS.ordConnected_times
                hIn hS.regularPartsCompatible' none ((K j).lim.toSpaceTime (x.1, ⟨x.2, hl'⟩)) ι ∧
              ∀ q'' : (K j₁).lim.Carrier,
                riemannianEDistOf (I := 𝓡 (K j₁).lim.dim) ((K j₁).lim.metric x.2) q' q'' <
                  ENNReal.ofReal r₀ → q'' ∈ Q j₁

/-! ## The glue -/

/-- **(S-1) ⇐ (R-a).** Take `ε₀`, `r₀` of (R-a). For `ε ≤ ε₀`, `x₀ ∈ P(z; ε) ⊆ P(z; ε₀)` and
`B(x₀, ρ) ⊆ B(x₀, s'' + ε₀)`, so the lifted parameter `(p, τ)` lies in `S_j`;
`convergenceChart_eventually_rebase_of_robust` (one box at a time, finitely many) re-expresses
the stage point in the box `j₁` with room `r₀` and `K_{j₁}.lim(p₁, τ) ∈ B(K_j.lim(p, τ), ι)`;
`regularSliceBall_trans` gives `B(x₀, ρ + ι)`. The time `τ` of a point of `P(z; s')` lies in
`[t(z) - s'², t(z) + s'²]`, strictly between two times of `I^∞`, so (T-c) makes it a
relatively interior stage time of `K_{j₁}`. -/
theorem regularStarBoxSliceStepRebase_of_room (hroom : RegularStarBoxRebaseRoomStatement.{u}) :
    RegularStarBoxSliceStepRebaseStatement.{u} := by
  intro I P A C W H hS hIn z θ hθ ha hb s' hs' hs'θ hun hcurv hsub s'' s₁ hs'' hs''₁ hs₁
    ms hms m K Q α β hQ hαβ himg hcov
  obtain ⟨ε₀, hε₀, r₀, hr₀, hR⟩ := hroom P C W H hS hIn z θ hθ ha hb s' hs' hs'θ hun hcurv hsub
    s'' s₁ hs'' hs''₁ hs₁ ms hms m K Q α β hQ hαβ himg hcov
  refine ⟨ε₀, hε₀, r₀, hr₀, fun ε hε hεε₀ ι hι => ?_⟩
  obtain ⟨a, haI, hat⟩ := ha
  obtain ⟨b, hbI, hbt⟩ := hb
  have hsθ : s' ^ 2 < θ ^ 2 := by
    rw [sq, sq]
    exact mul_self_lt_mul_self hs'.le hs'θ
  have hev := eventually_all.2 fun j : Fin m =>
    convergenceChart_eventually_rebase_of_robust K Q α β j (hQ j)
      {x : (K j).lim.Carrier × ℝ | x.1 ∈ Q j ∧ x.2 ∈ Icc (α j) (β j) ∧
          ∃ hl : x.2 ∈ (K j).lim.times, ∃ x₀ ∈ regularParabolicBall hS.ordConnected_times hIn
            hS.regularPartsCompatible' none z ε₀,
            (K j).lim.toSpaceTime (x.1, ⟨x.2, hl⟩) ∈ regularSliceBall hS.ordConnected_times hIn
              hS.regularPartsCompatible' none x₀ (s'' + ε₀)}
      (fun x hx => ⟨hx.1, hx.2.1, hx.2.2.fst⟩)
      (fun j₁ q' x => ∀ hl' : x.2 ∈ (K j).lim.times,
        q' ∈ Q j₁ ∧ x.2 ∈ Icc (α j₁) (β j₁) ∧ ∃ hl₁' : x.2 ∈ (K j₁).lim.times,
          (K j₁).lim.toSpaceTime (q', ⟨x.2, hl₁'⟩) ∈ regularSliceBall hS.ordConnected_times
            hIn hS.regularPartsCompatible' none ((K j).lim.toSpaceTime (x.1, ⟨x.2, hl'⟩)) ι ∧
          ∀ q'' : (K j₁).lim.Carrier,
            riemannianEDistOf (I := 𝓡 (K j₁).lim.dim) ((K j₁).lim.metric x.2) q' q'' <
              ENNReal.ofReal r₀ → q'' ∈ Q j₁)
      (fun p τ hcl => by
        obtain ⟨j₁, q, hl, hl₁, heq, U, hU, V, hV, h⟩ := hR ι hι j p τ hcl
        exact ⟨j₁, q, hl, hl₁, heq, U, hU, V, hV, fun q' hq' x hx hxS =>
          h q' hq' x hx hxS.1 hxS.2.1⟩)
  filter_upwards [hev, ConvergenceChart.eventually_mem_openTimes_chart K
    (hS.ordConnected_times none) haI hbI] with k hk hopen
  rintro τ x₀ hx₀ ρ hρ u ⟨j, p, hp, hτ, hs, hl, hmem, hu⟩
  have hx₀' := regularParabolicBall_mono_of_nonneg hS.ordConnected_times hIn
    hS.regularPartsCompatible' none z hε.le hεε₀ hx₀
  have hmem' := regularSliceBall_mono x₀ (show ρ ≤ s'' + ε₀ by linarith) hmem
  obtain ⟨j₁, p₁, hs₁, heq, hG⟩ := hk j (p, τ) ⟨hp, hτ, hl, x₀, hx₀', hmem'⟩ hs.1
  obtain ⟨hp₁, hτ₁, hl₁, hball, hroom'⟩ := hG hl
  have htz := regularParabolicBall_time_abs_le (himg j p hp τ hl hτ)
  have htz' : |τ - z.time| ≤ s' ^ 2 := htz
  obtain ⟨h1, h2⟩ := abs_le.1 htz'
  refine ⟨j₁, p₁, hp₁, hτ₁, hopen j₁ τ (hαβ j₁ hτ₁) (by linarith) (by linarith), hl₁,
    regularSliceBall_trans hmem hball, hu.trans heq, hroom'⟩

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]

/-- **B1-iii over (R-a), (S-2), (ii-b)**: `nashRowLimitCurvatureRadiusFloor'_of_sliceStepChildren`
with (S-1) from `regularStarBoxSliceStepRebase_of_room`. -/
theorem nashRowLimitCurvatureRadiusFloor'_of_rebaseRoom
    (hroom : RegularStarBoxRebaseRoomStatement.{u})
    (hexit : RegularStarBoxSliceStepExitStatement.{u})
    (hB : RegularParabolicBallSliceDepthStatement.{u}) :
    NashRowLimitCurvatureRadiusFloorStatement'.{u} E :=
  nashRowLimitCurvatureRadiusFloor'_of_sliceStepChildren
    (regularStarBoxSliceStepRebase_of_room hroom) hexit hB

end RicciFlow.Bamler.Structure
