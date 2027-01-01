/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RegularStarBoxChainTransitionSplit

/-! # (T-b) The uniform stage box transition over a robust ladder

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Cl_rrm_conv_pt` (a) (l.4804–4806), citing
Bamler II (arXiv:2008.09298v2), Theorem 9.21(c) and Claim 9.21.1. This file proves the child
(T-b) `RegularStarBoxLadderTransitionStatement` of `RegularStarBoxChainTransitionSplit.lean`.

For a fixed level `i < N` and box `j`, the proof is by contradiction. If the transition fails
for infinitely many stages `k`, pick a failing stage parameter `(p_k, τ_k)` in the compact set
`Q_j × [α_j, β_j]` for each of them, and a further convergent subsequence `κ` with limit
`(p, τ)`. The limit lies in the closure of the parameter set of `(i, j)`, so the robust ladder
gives a box `j₁`, a point `q ∈ int Q_{j₁}` with `K_j.lim(p, τ) = K_{j₁}.lim(q, τ)`, a margin
`δ > 0` and a neighbourhood `U` of `q`. The stage points `x_k = (K_j.chart k)(ψ_k(p_k), τ_k)`
converge within the correspondence to `K_j.lim(p, τ)` (`converges_iff` of `K_j` along `κ`), and
`converges_iff` of `K_{j₁}` along `κ` writes `x_k = (K_{j₁}.chart k)(ψ_k(q_k), τ_k')` with
`(q_k, τ_k') → (q, τ)` and `τ_k' = τ_k`. Eventually `q_k ∈ U ∩ Q_{j₁}` and `|τ_k - τ| < δ`, so
`q_k` is a valid transition, a contradiction.

Main results:
* `regularStarBoxLadderTransition_level` : the transition for one level `i` and one box `j`;
* `regularStarBoxLadderTransition` : (T-b) `RegularStarBoxLadderTransitionStatement`;
* `regularStarBoxChainTransition_of_tubeLadder` : (C-trans) ⇐ (T-a);
* `nashRowLimitCurvatureRadiusFloor'_of_sliceChildren_tubeLadder` :
  B1-iii ⇐ (ii-a) + (ii-b) + (T-a).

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

/-- A chart point depends only on the real value of its time. -/
theorem regularChart_toSpaceTime_time_congr {I' : Set ℝ} {F : MetricFlow.{u} I'}
    (φ : F.RegularChart) (x : φ.Carrier) {a b : ℝ} (hab : a = b) (ha : a ∈ φ.times)
    (hb : b ∈ φ.times) : φ.toSpaceTime (x, ⟨a, ha⟩) = φ.toSpaceTime (x, ⟨b, hb⟩) := by
  subst hab
  rfl

/-- **Transfer of chart coordinates between two charts of Theorem 9.21(c).** If two charts
satisfy `ConvergesIff` and their limit points agree, `lim₁(p₁, t₁) = lim₂(p₂, t₂)`, then stage
coordinates in the first chart converging to `(p₁, t₁)` give stage coordinates of the same stage
points in the second chart converging to `(p₂, t₂)`: `⇐` of the first, then `⇒` of the second. -/
theorem convergesIff_transfer {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)}
    {A : Set ℝ} {C : MetricFlow.Correspondence.{u, u} (fun o => (P o).flow) A} {J : Set ℝ}
    {lim₁ lim₂ : (P none).flow.RegularChart}
    {chart₁ chart₂ : ∀ n : ℕ, (P (some n)).flow.RegularChart}
    {toC₁ : ∀ n : ℕ, lim₁.Carrier → (chart₁ n).Carrier}
    {toC₂ : ∀ n : ℕ, lim₂.Carrier → (chart₂ n).Carrier}
    (h₁ : ConvergesIff P C J lim₁ chart₁ toC₁) (h₂ : ConvergesIff P C J lim₂ chart₂ toC₂)
    {p₁ : lim₁.Carrier} {t₁ : lim₁.times} {p₂ : lim₂.Carrier} {t₂ : lim₂.times}
    (heq : lim₁.toSpaceTime (p₁, t₁) = lim₂.toSpaceTime (p₂, t₂))
    (xs : ∀ n, (P (some n)).flow.SpaceTime) (q : ℕ → lim₁.Carrier × ℝ)
    (hq : ∀ᶠ n in atTop, ∃ h : (q n).2 ∈ (chart₁ n).times,
      (q n).2 ∈ lim₁.times ∧ (chart₁ n).toSpaceTime (toC₁ n (q n).1, ⟨(q n).2, h⟩) = xs n)
    (hlim : Tendsto q atTop (𝓝 (p₁, (t₁ : ℝ)))) :
    ∃ q' : ℕ → lim₂.Carrier × ℝ, (∀ᶠ n in atTop, ∃ h : (q' n).2 ∈ (chart₂ n).times,
        (q' n).2 ∈ lim₂.times ∧ (chart₂ n).toSpaceTime (toC₂ n (q' n).1, ⟨(q' n).2, h⟩) = xs n) ∧
      Tendsto q' atTop (𝓝 (p₂, (t₂ : ℝ))) := by
  have h := (h₁ p₁ t₁ xs).2 ⟨q, hq, hlim⟩
  rw [heq] at h
  exact (h₂ p₂ t₂ xs).1 h

/-- **(T-b) for one level and one box.** For a robust ladder at level `i` (the `i`-clause of
`RegularStarBoxLadderRobust`) and a box `j` with `Q_j` compact: eventually in `k`, every stage
chart point `(K_j.chart k)(ψ^j_k(p), τ)` (`p ∈ Q_j`, `τ ∈ [α_j, β_j]` a stage chart time,
`|τ - t(z)| ≤ T`) with `K_j.lim(p, τ) ∈ D i` equals `(K_{j₁}.chart k)(ψ^{j₁}_k(p₁), τ)` for a
box `j₁` and `p₁ ∈ Q_{j₁}` with the forward limit property into `D (i + 1)`. Claim 9.21.1 by
contradiction, a compact subsequence and `converges_iff` twice. -/
theorem regularStarBoxLadderTransition_level {I : Option ℕ → Set ℝ}
    {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (P o).flow) A} {W : Set ℝ}
    {ms : ℕ → ℕ} {m : ℕ}
    (K : Fin m → ConvergenceChart (fun o => P (o.map ms)) (C.reindex (Option.map ms)) W)
    (Q : ∀ j, Set (K j).lim.Carrier) (α β : Fin m → ℝ) (z : (P none).flow.SpaceTime)
    (T η : ℝ) (D : ℕ → Set (P none).flow.SpaceTime) (i : ℕ) (j : Fin m)
    (hQ : IsCompact (Q j))
    (hrob : ∀ (j : Fin m) (p : (K j).lim.Carrier) (τ : ℝ),
      (p, τ) ∈ closure {x : (K j).lim.Carrier × ℝ | x.1 ∈ Q j ∧ x.2 ∈ Icc (α j) (β j) ∧
        |x.2 - z.time| ≤ T ∧
        ∃ hl : x.2 ∈ (K j).lim.times, (K j).lim.toSpaceTime (x.1, ⟨x.2, hl⟩) ∈ D i} →
      ∃ j₁, ∃ q ∈ interior (Q j₁), ∃ (hl : τ ∈ (K j).lim.times) (hl₁ : τ ∈ (K j₁).lim.times),
        (K j).lim.toSpaceTime (p, ⟨τ, hl⟩) = (K j₁).lim.toSpaceTime (q, ⟨τ, hl₁⟩) ∧
        ∃ δ : ℝ, 0 < δ ∧ ∃ U ∈ 𝓝 q, ∀ q' ∈ U, ∀ t' : ℝ, |t' - τ| ≤ η + δ → |t' - z.time| ≤ T →
          t' ∈ Icc (α j₁) (β j₁) ∧ ∃ hl' : t' ∈ (K j₁).lim.times,
            (K j₁).lim.toSpaceTime (q', ⟨t', hl'⟩) ∈ D (i + 1)) :
    ∀ᶠ k in atTop, ∀ τ : ℝ, |τ - z.time| ≤ T → ∀ p ∈ Q j, τ ∈ Icc (α j) (β j) →
      ∀ (hs : τ ∈ ((K j).chart k).times) (hl : τ ∈ (K j).lim.times),
        (K j).lim.toSpaceTime (p, ⟨τ, hl⟩) ∈ D i →
        ∃ j₁, ∃ p₁ ∈ Q j₁, ∃ hs₁ : τ ∈ ((K j₁).chart k).times,
          ((K j).chart k).toSpaceTime ((K j).toCarrier k p, ⟨τ, hs⟩) =
              ((K j₁).chart k).toSpaceTime ((K j₁).toCarrier k p₁, ⟨τ, hs₁⟩) ∧
            ∀ t' ∈ Icc (τ - η) (τ + η) ∩ (P (some (ms k))).times, |t' - z.time| ≤ T →
              t' ∈ Icc (α j₁) (β j₁) ∧ ∃ hl' : t' ∈ (K j₁).lim.times,
                (K j₁).lim.toSpaceTime (p₁, ⟨t', hl'⟩) ∈ D (i + 1) := by
  by_contra hcon
  rw [not_eventually] at hcon
  obtain ⟨φ, hφ, hbad⟩ := extraction_of_frequently_atTop hcon
  -- a failing stage parameter for every stage of the subsequence `φ`
  have hbad' : ∀ n, ∃ τ : ℝ, ∃ p : (K j).lim.Carrier, |τ - z.time| ≤ T ∧ p ∈ Q j ∧
      τ ∈ Icc (α j) (β j) ∧ ∃ (hs : τ ∈ ((K j).chart (φ n)).times)
        (hl : τ ∈ (K j).lim.times), (K j).lim.toSpaceTime (p, ⟨τ, hl⟩) ∈ D i ∧
        ¬∃ j₁, ∃ p₁ ∈ Q j₁, ∃ hs₁ : τ ∈ ((K j₁).chart (φ n)).times,
          ((K j).chart (φ n)).toSpaceTime ((K j).toCarrier (φ n) p, ⟨τ, hs⟩) =
              ((K j₁).chart (φ n)).toSpaceTime ((K j₁).toCarrier (φ n) p₁, ⟨τ, hs₁⟩) ∧
            ∀ t' ∈ Icc (τ - η) (τ + η) ∩ (P (some (ms (φ n)))).times, |t' - z.time| ≤ T →
              t' ∈ Icc (α j₁) (β j₁) ∧ ∃ hl' : t' ∈ (K j₁).lim.times,
                (K j₁).lim.toSpaceTime (p₁, ⟨t', hl'⟩) ∈ D (i + 1) := by
    intro n
    by_contra hno
    apply hbad n
    intro τ hτ p hp hτj hs hl hD
    by_contra hfail
    exact hno ⟨τ, p, hτ, hp, hτj, hs, hl, hD, hfail⟩
  choose τs ps hτs hps hτjs hss hls hDs hfails using hbad'
  -- a convergent further subsequence `ψ` in the compact `Q_j × [α_j, β_j]`
  have : SecondCountableTopology (K j).lim.Carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin (K j).lim.dim)) _
  obtain ⟨⟨p, τ⟩, -, ψ, hψ, hlim⟩ := (hQ.prod isCompact_Icc).tendsto_subseq
    (x := fun n => (ps n, τs n)) fun n => ⟨hps n, hτjs n⟩
  have hcl : (p, τ) ∈ closure {x : (K j).lim.Carrier × ℝ | x.1 ∈ Q j ∧
      x.2 ∈ Icc (α j) (β j) ∧ |x.2 - z.time| ≤ T ∧
      ∃ hl : x.2 ∈ (K j).lim.times, (K j).lim.toSpaceTime (x.1, ⟨x.2, hl⟩) ∈ D i} :=
    mem_closure_of_tendsto hlim (Eventually.of_forall fun n =>
      ⟨hps (ψ n), hτjs (ψ n), hτs (ψ n), hls (ψ n), hDs (ψ n)⟩)
  -- the robust box `j₁` at the limit parameter
  obtain ⟨j₁, q, hq, hl, hl₁, heq, δ, hδ, U, hU, hfwd⟩ := hrob j p τ hcl
  have hκ : StrictMono (φ ∘ ψ) := hφ.comp hψ
  let xs : ∀ n, (P (some (ms (φ (ψ n))))).flow.SpaceTime := fun n =>
    ((K j).chart (φ (ψ n))).toSpaceTime
      ((K j).toCarrier (φ (ψ n)) (ps (ψ n)), ⟨τs (ψ n), hss (ψ n)⟩)
  -- `converges_iff` of `K_j` (`⇐`) and of `K_{j₁}` (`⇒`) along `φ ∘ ψ`
  obtain ⟨qs, hqs, hqlim⟩ := convergesIff_transfer ((K j).converges_iff _ hκ)
    ((K j₁).converges_iff _ hκ) heq xs (fun n => (ps (ψ n), τs (ψ n)))
    (Eventually.of_forall fun n => ⟨hss (ψ n), hls (ψ n), rfl⟩) hlim
  have hq1 : Tendsto (fun n => (qs n).1) atTop (𝓝 q) := (continuous_fst.tendsto _).comp hqlim
  have hτlim : Tendsto (fun n => τs (ψ n)) atTop (𝓝 τ) := (continuous_snd.tendsto _).comp hlim
  have hev : ∀ᶠ n in atTop, (qs n).1 ∈ U ∧ (qs n).1 ∈ interior (Q j₁) ∧
      τs (ψ n) ∈ Ioo (τ - δ) (τ + δ) :=
    (hq1.eventually_mem hU).and ((hq1.eventually_mem (isOpen_interior.mem_nhds hq)).and
      (hτlim.eventually_mem (Ioo_mem_nhds (by linarith) (by linarith))))
  obtain ⟨n, ⟨h2, -, hx⟩, hqU, hqQ, hτn1, hτn2⟩ := (hqs.and hev).exists
  -- the chart point of `K_{j₁}` carries the time `τ_k`
  have htime : (qs n).2 = τs (ψ n) :=
    congrArg (fun x : (P (some (ms (φ (ψ n))))).flow.SpaceTime => (x.time : ℝ)) hx
  refine hfails (ψ n) ⟨j₁, (qs n).1, interior_subset hqQ, htime ▸ h2, ?_, ?_⟩
  · exact hx.symm.trans (regularChart_toSpaceTime_time_congr _ _ htime h2 _)
  · rintro t' ⟨⟨ht1, ht2⟩, -⟩ ht'z
    refine hfwd (qs n).1 hqU t' ?_ ht'z
    rw [abs_le]
    constructor <;> linarith

/-- **(T-b) `RegularStarBoxLadderTransitionStatement`** (Claim 9.21.1 over a compact parameter
set): `regularStarBoxLadderTransition_level` for each of the finitely many levels `i < N` and
boxes `j`, combined by `eventually_all`; a relatively interior stage time is a stage time. -/
theorem regularStarBoxLadderTransition : RegularStarBoxLadderTransitionStatement.{u} := by
  intro _ _ _ _ _ _ _ _ z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m K Q α β hQ _ _ _ η _ N D
    hrob
  have hev := eventually_all.2 fun i : Fin N => eventually_all.2 fun j : Fin m =>
    regularStarBoxLadderTransition_level K Q α β z _ η D i j (hQ j) (hrob i i.2)
  filter_upwards [hev] with k hk
  intro i hi τ hτ j p hp hτj hs hl hDi
  exact hk ⟨i, hi⟩ j τ hτ p hp hτj hs.1 hl hDi

/-- **(C-trans) ⇐ (T-a)**: `regularStarBoxChainTransition_of_children` with (T-b) proved. -/
theorem regularStarBoxChainTransition_of_tubeLadder
    (hlad : RegularStarBoxTubeLadderStatement.{u}) : RegularStarBoxChainTransitionStatement.{u} :=
  regularStarBoxChainTransition_of_children hlad regularStarBoxLadderTransition

universe uE
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]

/-- **B1-iii over (ii-a), (ii-b), (T-a)**:
`nashRowLimitCurvatureRadiusFloor'_of_sliceChildren_ladderChildren` with (T-b) proved. -/
theorem nashRowLimitCurvatureRadiusFloor'_of_sliceChildren_tubeLadder
    (hA : RegularStarBoxSliceLiftNearStatement.{u})
    (hB : RegularParabolicBallSliceDepthStatement.{u})
    (hlad : RegularStarBoxTubeLadderStatement.{u}) :
    NashRowLimitCurvatureRadiusFloorStatement'.{u} E :=
  nashRowLimitCurvatureRadiusFloor'_of_sliceChildren_ladderChildren hA hB hlad
    regularStarBoxLadderTransition

end RicciFlow.Bamler.Structure
