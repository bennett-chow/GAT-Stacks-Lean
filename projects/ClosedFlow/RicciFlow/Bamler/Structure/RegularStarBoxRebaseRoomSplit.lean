/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RegularStarBoxSliceStepRebaseProof
import RicciFlow.Bamler.Structure.RegularStarBoxSliceStepExitProof
import RicciFlow.Bamler.MetricFlow.RegularPartIntrinsicK
import RicciFlow.Bamler.MetricFlow.RegularPartIntrinsicBall
import RicciFlow.Bamler.MetricFlow.Lemma923ChartIsometry
import RicciFlow.Bamler.Structure.SpacetimeWorldlineChartStepProof
import RicciFlow.Bamler.Structure.ConvergenceChartSliceExitLinkProof

/-! # (R-a) the rebase room cover, over capture and a Lebesgue room

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Cl_rrm_conv_pt` (a) (l.4800–4806). The
limit-level child (R-a) `RegularStarBoxRebaseRoomStatement` (`RegularStarBoxSliceStepRebaseProof`)
is closed over:

* (Ra-1) capture = (ii-b) `RegularParabolicBallSliceDepthStatement` (existing, already a leaf of
  B1-iii): for some `ε₀ > 0`, `B(x₀, s'' + ε₀) ⊆ P(z; (s'' + s₁)/2)` for `x₀ ∈ P(z; ε₀)`; with the
  proved (L-2) `regularStarBoxClosureCapture` the closure points of `S_j` map into `P(z; ρ')`,
  `ρ' = (s'' + 3 s₁)/4 < s₁`;
* (Ra-2) `RegularStarBoxRoomLebesgueStatement` (new): a uniform room `2 r₀` of the box cover
  over `P(z; ρ')`, `ρ' < s₁`;
* (Ra-3a) `RegularChartSliceNearStatement` (two charts of one flow, PROVED here as
  `regularChartSliceNear`): where two regular charts meet, nearby chart points at a common
  relatively interior time are slice-close;
* (Ra-3b) `RegularChartRoomPersistenceStatement` (one chart, PROVED here as
  `regularChartRoomPersistence`): a room `R` at `(q, τ)` gives a room `r < R` at all nearby
  `(q', τ')`.

So (R-a) rests on (ii-b) (already a leaf of B1-iii) and the one new open child (Ra-2).

Quantifier check against the NL-1 flaw (J416/J422): (R-a) is a statement about the limit flow
only. The one exact equality, `K_j.lim(p, τ) = K_{j₁}.lim(q, τ)`, is an equality of two limit
chart points given by the cover; the nearby points carry the slack `ι`, chosen after `ε₀, r₀`
and before `U, V`; the room `r₀` is chosen before the closure point and comes from a Lebesgue
argument on a compact tube (Ra-2), then is halved by (Ra-3b). No stage-level transition error
enters.

Main results:
* `regularChartSliceNear`: (Ra-3a), with the two-sided chart distance continuity
  `regularChart_eventually_riemannianEDistOf_lt_of_mem_nhds`;
* `regularStarBoxRebaseRoom_of_children`: (R-a) ⇐ (ii-b) + (Ra-2) + (Ra-3a) + (Ra-3b);
* `regularChartRoomPersistence`: (Ra-3b);
* `regularStarBoxRebaseRoom_of_lebesgue_persistence`: (R-a) ⇐ (ii-b) + (Ra-2) + (Ra-3b);
* `regularStarBoxRebaseRoom_of_lebesgue`: (R-a) ⇐ (ii-b) + (Ra-2);
* `regularStarBoxSliceStepRebase_of_roomChildren`: (S-1) ⇐ (ii-b) + (Ra-2);
* `nashRowLimitCurvatureRadiusFloor'_of_roomChildren_exitChild`: B1-iii ⇐ (ii-b) + (Ra-2) + (X).
* `regularStarBoxRebaseRoom_of_roomLebesgue`: (R-a) ⇐ (Ra-2) alone ((ii-b) proved, J463);
* `nashRowLimitCurvatureRadiusFloor'_of_rebaseRoomAlone`: B1-iii ⇐ (R-a) alone ((X-2L) proved,
  J462); `nashRowLimitCurvatureRadiusFloor'_of_roomLebesgue`: B1-iii ⇐ (Ra-2) alone.

Not used: `NashRowStarCoverStatement'`, B / B1 / B1-ii, `Lem_tdrrm` (g), constants of
`Box216BridgeTransport`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter
open DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness RicciFlow.Geometry
open Bamler Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Topology NNReal ENNReal Manifold

universe u
namespace RicciFlow.Bamler.Structure

/-! ## The children -/

/-- **(Ra-2) A uniform room of the box cover over a smaller parabolic ball.** With the
hypotheses of (R-a): for `ρ < s₁` there is `r₀ > 0` such that every `x ∈ P(z; ρ)` is
`K_{j₁}.lim(q, t(x))` for a box `j₁`, `q ∈ int Q_{j₁}` and `t(x) ∈ (α_{j₁}, β_{j₁})`, with room
`B_{g^∞_{t(x)}}(q, 2 r₀) ⊆ Q_{j₁}`.

*Source.* Bamler III `Cl_rrm_conv_pt` (a), l.4804–4806 (the boxes cover a compact tube).

*Why true.* As in (L-1) `regularStarBoxLebesgue` (J421): the tube
`L = {y(t) : y ∈ cl B(z, max ρ 0), |t - t(z)| ≤ ρ²}` is compact, contains `P(z; ρ)` and lies in
`P(z; s₁)`. By `hcov` each `x ∈ L` is `K_j.lim(q, t(x))` with `q ∈ int Q_j`,
`t(x) ∈ (α_j, β_j)`; the room `sup {r : B_{g_{t(x)}}(q, r) ⊆ Q_j}` is positive (small
Riemannian balls lie in a given neighbourhood) and, by (Ra-3b), bounded below near `(q, t(x))`.
So the sets `O_{j, r} = K_j.lim {(q, t) : q ∈ int Q_j, t ∈ (α_j, β_j), room > 2 r}` are open
(open embedding), increase as `r ↓ 0` and cover `L`; a finite subcover gives `r₀`.

*Size.* 120–180 lines (J421's tube and finite subcover; positivity of the room). -/
def RegularStarBoxRoomLebesgueStatement : Prop :=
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
      ∀ ρ : ℝ, ρ < s₁ → ∃ r₀ : ℝ, 0 < r₀ ∧
        ∀ x ∈ regularParabolicBall hS.ordConnected_times hIn hS.regularPartsCompatible' none z ρ,
          ∃ j₁, ∃ q ∈ interior (Q j₁), ∃ hs : (x.time : ℝ) ∈ (K j₁).lim.times,
            (x.time : ℝ) ∈ Ioo (α j₁) (β j₁) ∧ (K j₁).lim.toSpaceTime (q, ⟨x.time, hs⟩) = x ∧
            ∀ q'' : (K j₁).lim.Carrier,
              riemannianEDistOf (I := 𝓡 (K j₁).lim.dim) ((K j₁).lim.metric x.time) q q'' <
                ENNReal.ofReal (2 * r₀) → q'' ∈ Q j₁

/-- **(Ra-3a) Where two regular charts meet, nearby chart points are slice-close.** For regular
charts `φ, ψ` of the limit flow with `φ(p, τ) = ψ(q, τ)`, `τ` an interior time of `ψ`, and
`ι > 0`, there are neighbourhoods `U ∋ q`, `V ∋ (p, τ)` such that for `q' ∈ U` and `x ∈ V` at a
relatively interior time of both charts, `ψ(q', x.2) ∈ B(φ(x.1, x.2), ι)` (slice ball of the
regular part).

*Source.* Journal Definitions 9.2, 9.11 (`sliceBall`, regular charts); Bamler III
`Cl_rrm_conv_pt` (a), l.4800–4806.

*Why true.* `ψ.toSpaceTime` is an open embedding, so for `(p', τ')` near `(p, τ)`,
`φ(p', τ') = ψ(q'', τ')` with `q'' → q` (continuity of `φ` and of the inverse of `ψ` on its open
range). By `mem_regularSliceBall_of_riemannianEDistOf_lt` the slice distance is at most
`d_{g^ψ_{τ'}}(q'', q')`, which is at most the `g^ψ_{τ'}`-length of a coordinate segment in a chart
around `q`; it is `< ι` for `q', q''` near `q` and `τ'` near `τ` (`g^ψ` continuous in `(t, x)`
near the interior time `τ`).

*Size.* 100–150 lines (inverse of an open embedding; a chart-segment length bound). -/
def RegularChartSliceNearStatement : Prop :=
  ∀ {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)}
    (hI : ∀ o, (P o).times.OrdConnected) (hIn : ∀ o, (P o).times.Nontrivial)
    (hcompat : RegularPartsCompatible P)
    (φ ψ : (P none).flow.RegularChart) (p : φ.Carrier) (q : ψ.Carrier) (τ : ℝ)
    (hl : τ ∈ φ.times) (hl₁ : τ ∈ ψ.times), ψ.times ∈ 𝓝 τ →
    φ.toSpaceTime (p, ⟨τ, hl⟩) = ψ.toSpaceTime (q, ⟨τ, hl₁⟩) →
    ∀ ι : ℝ, 0 < ι → ∃ U ∈ 𝓝 q, ∃ V ∈ 𝓝 (p, τ), ∀ q' ∈ U, ∀ x ∈ V,
      ∀ (hφ : x.2 ∈ φ.openTimes) (hψ : x.2 ∈ ψ.openTimes),
        ψ.toSpaceTime (q', ⟨x.2, hψ.1⟩) ∈
          regularSliceBall hI hIn hcompat none (φ.toSpaceTime (x.1, ⟨x.2, hφ.1⟩)) ι

/-- **(Ra-3b) Persistence of a room in a regular chart.** For a regular chart `φ` of a metric
flow, a compact `Q`, an interior chart time `τ` and `r < R`: if `B_{g_τ}(q, R) ⊆ Q`, then
`B_{g_{τ'}}(q', r) ⊆ Q` for all `q'` near `q` and all chart times `τ'` near `τ`.

*Source.* Standard (continuity of the Ricci flow metric `g'` in `(t, x)`); used in Bamler III
`Cl_rrm_conv_pt` (a), l.4804–4806.

*Why true.* Take `r < R' < R`. On the compact `Q`, `g_τ ≤ λ² g_{τ'}` with `λ → 1` as `τ' → τ`
(joint continuity of `g'`, an interior time). For `d_{g_τ}(q, q') < δ` and a path from `q'` of
`g_{τ'}`-length `< r`: up to its first exit from `B_{g_τ}(q, R') ⊆ Q` it has `g_τ`-length `< λ r`,
so it stays in `B_{g_τ}(q, δ + λ r)`; with `δ + λ r < R'` it never exits, and its endpoint lies
in `Q`.

*Size.* 120–180 lines (uniform `C⁰` comparison of `g_{τ'}` and `g_τ` on a compact; first exit
along a near-minimising path). -/
def RegularChartRoomPersistenceStatement : Prop :=
  ∀ {I : Set ℝ} (F : MetricFlow.{u} I) (φ : F.RegularChart) (Q : Set φ.Carrier), IsCompact Q →
    ∀ (q : φ.Carrier) (τ : ℝ), φ.times ∈ 𝓝 τ → ∀ R r : ℝ, r < R →
    (∀ q'' : φ.Carrier, riemannianEDistOf (I := 𝓡 φ.dim) (φ.metric τ) q q'' <
        ENNReal.ofReal R → q'' ∈ Q) →
    ∃ U ∈ 𝓝 q, ∃ η : ℝ, 0 < η ∧ ∀ q' ∈ U, ∀ τ' ∈ φ.times, |τ' - τ| < η →
      ∀ q'' : φ.Carrier, riemannianEDistOf (I := 𝓡 φ.dim) (φ.metric τ') q' q'' <
        ENNReal.ofReal r → q'' ∈ Q

/-! ## (Ra-3a) proved -/

/-- **Chart distances are small near an interior time, two-sided**: for a regular chart `φ`, an
interior chart time `t` and `a ∈ M'`, `d_{g'_s}(a, b) → 0` as `(s, b) → (t, a)` (the chart Ricci
flow is a continuous family of metrics on a compact interval around `t`). -/
theorem regularChart_eventually_riemannianEDistOf_lt_of_mem_nhds {I : Set ℝ}
    {F : MetricFlow.{u} I} (φ : F.RegularChart) {t : ℝ} (ht : φ.times ∈ 𝓝 t) (a : φ.Carrier)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∀ᶠ q in 𝓝 t ×ˢ 𝓝 a, riemannianEDistOf (I := 𝓡 φ.dim) (φ.metric q.1) a q.2 < ε := by
  obtain ⟨c, d, ⟨hct, htd⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 ht
  have hc : (c + t) / 2 ∈ φ.times := hsub ⟨by linarith, by linarith⟩
  have hd : (t + d) / 2 ∈ φ.times := hsub ⟨by linarith, by linarith⟩
  have hcd : (c + t) / 2 ≤ (t + d) / 2 := by linarith
  have hcont := ((φ.isRicciFlowOn.locallySmooth _ hc _ hd hcd).metricFamilySmoothOn
    hcd).metricQuadratic_continuousOn_carrier
  have hT : Icc ((c + t) / 2) ((t + d) / 2) ∈ 𝓝 t :=
    Icc_mem_nhds (by linarith) (by linarith)
  exact (RicciFlow.Geometry.eventually_riemannianEDistOf_lt_of_continuousOn φ.metric
    (T := Icc ((c + t) / 2) ((t + d) / 2)) ⟨by linarith, by linarith⟩ hcont a hε).filter_mono
      (prod_mono (nhdsWithin_eq_nhds.2 hT).ge le_rfl)

/-- **(Ra-3a) proved.** The open image `ψ(O × I'_ψ)` of a small open `O ∋ q` is a neighbourhood
of `φ(p, τ) = ψ(q, τ)`; its `φ`-preimage gives `V`; a point `φ(p', τ')` of it is `ψ(q'', τ')`
with `q'' ∈ O`, and `d_{g^ψ_{τ'}}(q'', q') < ι` by the two-sided chart distance continuity at
`(τ, q)` and the triangle inequality; `mem_regularSliceBall_of_riemannianEDistOf_lt` ends. -/
theorem regularChartSliceNear : RegularChartSliceNearStatement.{u} := by
  intro I P hI hIn hcompat φ ψ p q τ hl hl₁ hτ heq ι hι
  have hev := regularChart_eventually_riemannianEDistOf_lt_of_mem_nhds ψ hτ q
    (ε := ENNReal.ofReal (ι / 2)) (ENNReal.ofReal_pos.2 (half_pos hι))
  obtain ⟨A₁, hA₁, B₁, hB₁, hAB⟩ := mem_prod_iff.1 hev
  obtain ⟨O, hOB, hOopen, hqO⟩ := mem_nhds_iff.1 hB₁
  have hOimg : IsOpen (ψ.toSpaceTime '' (O ×ˢ univ)) :=
    ψ.isOpenEmbedding_toSpaceTime.isOpenMap _ (hOopen.prod isOpen_univ)
  have hmem : φ.toSpaceTime (p, ⟨τ, hl⟩) ∈ ψ.toSpaceTime '' (O ×ˢ univ) :=
    heq ▸ mem_image_of_mem _ ⟨hqO, mem_univ _⟩
  have hpre : φ.toSpaceTime ⁻¹' (ψ.toSpaceTime '' (O ×ˢ univ)) ∈
      𝓝 ((p, ⟨τ, hl⟩) : φ.Carrier × φ.times) :=
    φ.isOpenEmbedding_toSpaceTime.continuous.continuousAt.preimage_mem_nhds
      (hOimg.mem_nhds hmem)
  have hind : Topology.IsInducing
      (Prod.map (id : φ.Carrier → φ.Carrier) (Subtype.val : φ.times → ℝ)) :=
    Topology.IsInducing.id.prodMap Topology.IsInducing.subtypeVal
  rw [hind.nhds_eq_comap] at hpre
  obtain ⟨N, hN, hNsub⟩ := mem_comap.1 hpre
  refine ⟨B₁, hB₁, N ∩ Prod.snd ⁻¹' A₁, inter_mem hN
    (continuous_snd.continuousAt.preimage_mem_nhds hA₁), ?_⟩
  rintro q' hq' x ⟨hxN, hxA⟩ hφ hψ
  obtain ⟨⟨q'', s''⟩, ⟨hq''O, -⟩, hq''⟩ :=
    hNsub (show Prod.map id Subtype.val ((x.1, ⟨x.2, hφ.1⟩) : φ.Carrier × φ.times) ∈ N
      from hxN)
  have hs'' : s'' = ⟨x.2, hψ.1⟩ :=
    Subtype.ext (congrArg (fun y : (P none).flow.SpaceTime => (y.time : ℝ)) hq'')
  subst hs''
  have h1 : riemannianEDistOf (I := 𝓡 ψ.dim) (ψ.metric x.2) q q'' < ENNReal.ofReal (ι / 2) :=
    hAB (show (x.2, q'') ∈ A₁ ×ˢ B₁ from ⟨hxA, hOB hq''O⟩)
  have h2 : riemannianEDistOf (I := 𝓡 ψ.dim) (ψ.metric x.2) q q' < ENNReal.ofReal (ι / 2) :=
    hAB (show (x.2, q') ∈ A₁ ×ˢ B₁ from ⟨hxA, hq'⟩)
  have hlt : riemannianEDistOf (I := 𝓡 ψ.dim) (ψ.metric x.2) q'' q' < ENNReal.ofReal ι := by
    calc riemannianEDistOf (I := 𝓡 ψ.dim) (ψ.metric x.2) q'' q'
        ≤ riemannianEDistOf (I := 𝓡 ψ.dim) (ψ.metric x.2) q'' q +
          riemannianEDistOf (I := 𝓡 ψ.dim) (ψ.metric x.2) q q' :=
          riemannianEDistOf_triangle _ _ _ _
      _ < ENNReal.ofReal (ι / 2) + ENNReal.ofReal (ι / 2) := by
          rw [riemannianEDistOf_comm _ q'' q]
          exact ENNReal.add_lt_add h1 h2
      _ = ENNReal.ofReal ι := by
          rw [← ENNReal.ofReal_add (half_pos hι).le (half_pos hι).le, add_halves]
  have hball := mem_regularSliceBall_of_riemannianEDistOf_lt (hI := hI) (hIn := hIn)
    (hcompat := hcompat) ψ hψ q'' q' hlt
  rw [hq''] at hball
  exact hball

/-! ## (Ra-3b) proved -/

/-- **(Ra-3b) proved.** With `c = 2r/(r + R)`, `ρ = (r + R)/2` (so `c ρ = r`) and
`δ = (R - r)/4`: near `τ`, `c² g_τ ≤ g_{τ'}` on `Q` (the tube lemma on unit vectors,
`eventually_one_sub_mul_inner_le_inner_of_continuousOn`); for `d_τ(q, q') < δ` the closed ball
`B̄_{g_τ}(q', ρ)` lies in `B_{g_τ}(q, R) ⊆ Q`, so the closed-ball comparison
`ofReal_mul_riemannianEDistOf_le_of_closedBall_subset` gives
`c d_τ(q', q'') ≤ d_{τ'}(q', q'') < c ρ`, hence `q'' ∈ B̄_{g_τ}(q', ρ) ⊆ Q`. -/
theorem regularChartRoomPersistence : RegularChartRoomPersistenceStatement.{u} := by
  intro I F φ Q hQ q τ hτ R r hrR hR
  rcases le_or_gt r 0 with hr | hr
  · refine ⟨univ, univ_mem, 1, one_pos, fun q' _ τ' _ _ q'' h => ?_⟩
    rw [ENNReal.ofReal_of_nonpos hr] at h
    exact absurd h ENNReal.not_lt_zero
  have hrR' : 0 < r + R := by linarith
  set c : ℝ := 2 * r / (r + R) with hcdef
  set ρ : ℝ := (r + R) / 2 with hρdef
  set δ : ℝ := (R - r) / 4 with hδdef
  have hc0 : 0 < c := div_pos (by linarith) hrR'
  have hc1 : c < 1 := (div_lt_one hrR').2 (by linarith)
  have hcρ : c * ρ = r := by
    rw [hcdef, hρdef]
    field_simp
  -- a compact time interval around `τ` and the continuity of the metric on it
  obtain ⟨a, b, ⟨hat, htb⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 hτ
  have ha : (a + τ) / 2 ∈ φ.times := hsub ⟨by linarith, by linarith⟩
  have hb : (τ + b) / 2 ∈ φ.times := hsub ⟨by linarith, by linarith⟩
  have hab : (a + τ) / 2 ≤ (τ + b) / 2 := by linarith
  have hcont := ((φ.isRicciFlowOn.locallySmooth _ ha _ hb hab).metricFamilySmoothOn
    hab).metricQuadratic_continuousOn_carrier
  have hT : Icc ((a + τ) / 2) ((τ + b) / 2) ∈ 𝓝 τ := Icc_mem_nhds (by linarith) (by linarith)
  have hε : 0 < 1 - c ^ 2 := by nlinarith
  have hcmp := (RicciFlow.Geometry.eventually_one_sub_mul_inner_le_inner_of_continuousOn
    φ.metric (T := Icc ((a + τ) / 2) ((τ + b) / 2)) ⟨by linarith, by linarith⟩ hcont hQ
    hε).filter_mono (nhdsWithin_eq_nhds.2 hT).ge
  obtain ⟨η, hη, hηsub⟩ := Metric.eventually_nhds_iff.1 hcmp
  -- a neighbourhood of `q` of `g_τ`-radius `δ`
  have hev := regularChart_eventually_riemannianEDistOf_lt_of_mem_nhds φ hτ q
    (ε := ENNReal.ofReal δ) (ENNReal.ofReal_pos.2 (by linarith))
  obtain ⟨A₁, hA₁, B₁, hB₁, hAB⟩ := mem_prod_iff.1 hev
  refine ⟨B₁, hB₁, η, hη, fun q' hq' τ' _ hττ q'' hq'' => ?_⟩
  have hqq' : riemannianEDistOf (I := 𝓡 φ.dim) (φ.metric τ) q q' < ENNReal.ofReal δ :=
    hAB (show (τ, q') ∈ A₁ ×ˢ B₁ from ⟨mem_of_mem_nhds hA₁, hq'⟩)
  have hball : riemannianClosedBallOf (I := 𝓡 φ.dim) (φ.metric τ) q' ρ ⊆ Q := by
    intro y hy
    refine hR y ?_
    calc riemannianEDistOf (I := 𝓡 φ.dim) (φ.metric τ) q y
        ≤ riemannianEDistOf (I := 𝓡 φ.dim) (φ.metric τ) q q' +
          riemannianEDistOf (I := 𝓡 φ.dim) (φ.metric τ) q' y :=
          riemannianEDistOf_triangle _ _ _ _
      _ < ENNReal.ofReal δ + ENNReal.ofReal ρ :=
          ENNReal.add_lt_add_of_lt_of_le (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hy) hqq' hy
      _ = ENNReal.ofReal (δ + ρ) := (ENNReal.ofReal_add (by linarith) (by linarith)).symm
      _ < ENNReal.ofReal R := (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)
  have hKc : ∀ x ∈ Q, ∀ v : TangentSpace (𝓡 φ.dim) x,
      c ^ 2 * (φ.metric τ).inner x v v ≤ (φ.metric τ').inner x v v := by
    intro x hx v
    have h := hηsub (show dist τ' τ < η by rw [Real.dist_eq]; exact hττ) x hx v
    calc c ^ 2 * (φ.metric τ).inner x v v
        = (1 - (1 - c ^ 2)) * (φ.metric τ).inner x v v := by ring
      _ ≤ (φ.metric τ').inner x v v := h
  have hlt : riemannianEDistOf (I := 𝓡 φ.dim) (φ.metric τ') q' q'' <
      ENNReal.ofReal (c * ρ) := by rw [hcρ]; exact hq''
  have key := Lemma923Map.ofReal_mul_riemannianEDistOf_le_of_closedBall_subset
    (φ.metric τ) (φ.metric τ') hc0 hball hKc hlt
  refine hball (show riemannianEDistOf (I := 𝓡 φ.dim) (φ.metric τ) q' q'' ≤ ENNReal.ofReal ρ
    from le_of_lt (lt_of_not_ge fun hge => ?_))
  have h1 : ENNReal.ofReal c * ENNReal.ofReal ρ ≤
      ENNReal.ofReal c * riemannianEDistOf (I := 𝓡 φ.dim) (φ.metric τ) q' q'' :=
    by gcongr
  have h2 := (h1.trans key).trans_lt hlt
  rw [ENNReal.ofReal_mul hc0.le] at h2
  exact lt_irrefl _ h2

/-! ## The glue -/

/-- **(R-a) ⇐ (ii-b) + (Ra-2) + (Ra-3a) + (Ra-3b).** `ε₀` from (ii-b), so every parameter of
`S_j` maps into `P(z; (s'' + s₁)/2)`; the proved (L-2) `regularStarBoxClosureCapture` puts the
closure point `K_j.lim(p, τ)` in `P(z; ρ')`, `ρ' = (s'' + 3 s₁)/4`; (Ra-2) at `ρ'` (chosen before
`ι` and the closure point) gives the box `j₁`, `q` and the room `2 r₀`; (Ra-3b) halves the room
near `(q, τ)`, (Ra-3a) gives the slice closeness, and `τ ∈ (α_{j₁}, β_{j₁})` gives the time
window near `τ`. -/
theorem regularStarBoxRebaseRoom_of_children (hB : RegularParabolicBallSliceDepthStatement.{u})
    (hLeb : RegularStarBoxRoomLebesgueStatement.{u})
    (hNear : RegularChartSliceNearStatement.{u})
    (hPers : RegularChartRoomPersistenceStatement.{u}) :
    RegularStarBoxRebaseRoomStatement.{u} := by
  intro I P A C W H hS hIn z θ hθ ha hb s' hs' hs'θ hun hcurv hsub s'' s₁ hs'' hs''₁ hs₁
    ms hms m K Q α β hQ hαβ himg hcov
  obtain ⟨ε₀, hε₀, hdeep⟩ :=
    hB P C W H hS hIn z θ hθ ha hb s' hs' hs'θ hun hcurv s'' s₁ hs'' hs''₁ hs₁
  have hρ's₁ : (s'' + 3 * s₁) / 4 < s₁ := by linarith
  have hρρ' : (s'' + s₁) / 2 < (s'' + 3 * s₁) / 4 := by linarith
  obtain ⟨r₀, hr₀, hroom⟩ := hLeb P C W H hS hIn z θ hθ ha hb s' hs' hs'θ hun hcurv hsub
    s'' s₁ hs'' hs''₁ hs₁ ms hms m K Q α β hQ hαβ himg hcov _ hρ's₁
  refine ⟨ε₀, hε₀, r₀, hr₀, fun ι hι j p τ hcl => ?_⟩
  -- the closure point is a box parameter
  have hclosed : IsClosed {x : (K j).lim.Carrier × ℝ | x.1 ∈ Q j ∧ x.2 ∈ Icc (α j) (β j)} :=
    ((hQ j).isClosed.preimage continuous_fst).inter (isClosed_Icc.preimage continuous_snd)
  have hpτ : (p, τ) ∈ {x : (K j).lim.Carrier × ℝ | x.1 ∈ Q j ∧ x.2 ∈ Icc (α j) (β j)} := by
    refine closure_minimal ?_ hclosed hcl
    exact fun x hx => ⟨hx.1, hx.2.1⟩
  have hl : τ ∈ (K j).lim.times := (K j).lim.openTimes_subset (hαβ j hpτ.2)
  -- capture: (ii-b), then (L-2)
  have hcap := regularStarBoxClosureCapture P C W H hS hIn z θ hθ ha hb s' hs' hs'θ hun hcurv
    hsub s'' s₁ hs'' hs''₁ hs₁ ms hms m K Q α β hQ hαβ himg hcov _ _ hρρ' hρ's₁.le j p τ hl
    (closure_mono (fun x hx => by
      obtain ⟨-, -, hlx, x₀, hx₀, hmem⟩ := hx
      exact ⟨hlx, hdeep x₀ hx₀ _ hmem⟩) hcl)
  -- the box `j₁` with room `2 r₀`
  obtain ⟨j₁, q, hq, hs, hτ₁, heq, hR⟩ := hroom _ hcap
  have hτI : (K j₁).lim.times ∈ 𝓝 τ :=
    mem_of_superset (Ioo_mem_nhds hτ₁.1 hτ₁.2) fun t ht =>
      (K j₁).lim.openTimes_subset (hαβ j₁ (Ioo_subset_Icc_self ht))
  obtain ⟨U₁, hU₁, η, hη, hpers⟩ :=
    hPers _ (K j₁).lim (Q j₁) (hQ j₁) q τ hτI (2 * r₀) r₀ (by linarith) hR
  obtain ⟨U₂, hU₂, V₂, hV₂, hnear⟩ := hNear hS.ordConnected_times hIn
    hS.regularPartsCompatible' (K j).lim (K j₁).lim p q τ hl hs hτI heq.symm ι hι
  refine ⟨j₁, q, hl, hs, heq.symm, U₁ ∩ U₂ ∩ interior (Q j₁), ?_,
    V₂ ∩ (Prod.snd ⁻¹' Ioo (α j₁) (β j₁) ∩ Prod.snd ⁻¹' Ioo (τ - η) (τ + η)), ?_, ?_⟩
  · exact inter_mem (inter_mem hU₁ hU₂) (isOpen_interior.mem_nhds hq)
  · refine inter_mem hV₂ (inter_mem ?_ ?_)
    · exact continuous_snd.continuousAt.preimage_mem_nhds (Ioo_mem_nhds hτ₁.1 hτ₁.2)
    · exact continuous_snd.continuousAt.preimage_mem_nhds
        (Ioo_mem_nhds (by linarith) (by linarith))
  · rintro q' ⟨⟨hq'1, hq'2⟩, hq'3⟩ x ⟨hxV, hxI, hxη⟩ hxQ hxτ hl'
    have hx₁ : x.2 ∈ (K j₁).lim.openTimes := hαβ j₁ (Ioo_subset_Icc_self hxI)
    have hxabs : |x.2 - τ| < η := abs_sub_lt_iff.2 ⟨by linarith [hxη.2], by linarith [hxη.1]⟩
    exact ⟨interior_subset hq'3, Ioo_subset_Icc_self hxI, hx₁.1,
      hnear q' hq'2 x hxV (hαβ j hxτ) hx₁, hpers q' hq'1 x.2 hx₁.1 hxabs⟩

/-- **(R-a) ⇐ (ii-b) + (Ra-2) + (Ra-3b)**: `regularStarBoxRebaseRoom_of_children` with the
proved (Ra-3a) `regularChartSliceNear`. -/
theorem regularStarBoxRebaseRoom_of_lebesgue_persistence
    (hB : RegularParabolicBallSliceDepthStatement.{u})
    (hLeb : RegularStarBoxRoomLebesgueStatement.{u})
    (hPers : RegularChartRoomPersistenceStatement.{u}) :
    RegularStarBoxRebaseRoomStatement.{u} :=
  regularStarBoxRebaseRoom_of_children hB hLeb regularChartSliceNear hPers

/-- **(R-a) ⇐ (ii-b) + (Ra-2)**: with the proved (Ra-3b) `regularChartRoomPersistence`. -/
theorem regularStarBoxRebaseRoom_of_lebesgue (hB : RegularParabolicBallSliceDepthStatement.{u})
    (hLeb : RegularStarBoxRoomLebesgueStatement.{u}) : RegularStarBoxRebaseRoomStatement.{u} :=
  regularStarBoxRebaseRoom_of_lebesgue_persistence hB hLeb regularChartRoomPersistence

/-- **(R-a) ⇐ (Ra-2) alone**: (ii-b) is the proved
`regularParabolicBallSliceDepth_of_chartStepProof` (J463). -/
theorem regularStarBoxRebaseRoom_of_roomLebesgue
    (hLeb : RegularStarBoxRoomLebesgueStatement.{u}) : RegularStarBoxRebaseRoomStatement.{u} :=
  regularStarBoxRebaseRoom_of_lebesgue regularParabolicBallSliceDepth_of_chartStepProof hLeb

/-- **(S-1) ⇐ (ii-b) + (Ra-2)**: `regularStarBoxSliceStepRebase_of_room` with (R-a) from
`regularStarBoxRebaseRoom_of_lebesgue`. -/
theorem regularStarBoxSliceStepRebase_of_roomChildren
    (hB : RegularParabolicBallSliceDepthStatement.{u})
    (hLeb : RegularStarBoxRoomLebesgueStatement.{u}) :
    RegularStarBoxSliceStepRebaseStatement.{u} :=
  regularStarBoxSliceStepRebase_of_room (regularStarBoxRebaseRoom_of_lebesgue hB hLeb)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]

/-- **B1-iii over (ii-b), (Ra-2), (X)**:
`nashRowLimitCurvatureRadiusFloor'_of_rebase_exitChild` (J441) with (S-1) from
`regularStarBoxSliceStepRebase_of_roomChildren`. -/
theorem nashRowLimitCurvatureRadiusFloor'_of_roomChildren_exitChild
    (hB : RegularParabolicBallSliceDepthStatement.{u})
    (hLeb : RegularStarBoxRoomLebesgueStatement.{u})
    (hX : ConvergenceChartSliceExitStatement.{u}) :
    NashRowLimitCurvatureRadiusFloorStatement'.{u} E :=
  nashRowLimitCurvatureRadiusFloor'_of_rebase_exitChild
    (regularStarBoxSliceStepRebase_of_roomChildren hB hLeb) hX hB

/-- **B1-iii ⇐ (R-a) alone**: J463's `nashRowLimitCurvatureRadiusFloor'_of_room_exitLink` with
J462's proved (X-2L) `convergenceChartSliceExitLink`. (The name
`nashRowLimitCurvatureRadiusFloor'_of_rebaseRoom` is J440's three-hypothesis closer.) -/
theorem nashRowLimitCurvatureRadiusFloor'_of_rebaseRoomAlone
    (hroom : RegularStarBoxRebaseRoomStatement.{u}) :
    NashRowLimitCurvatureRadiusFloorStatement'.{u} E :=
  nashRowLimitCurvatureRadiusFloor'_of_room_exitLink hroom convergenceChartSliceExitLink

/-- **B1-iii ⇐ (Ra-2) alone**: `nashRowLimitCurvatureRadiusFloor'_of_rebaseRoomAlone` with (R-a)
from `regularStarBoxRebaseRoom_of_roomLebesgue`. -/
theorem nashRowLimitCurvatureRadiusFloor'_of_roomLebesgue
    (hLeb : RegularStarBoxRoomLebesgueStatement.{u}) :
    NashRowLimitCurvatureRadiusFloorStatement'.{u} E :=
  nashRowLimitCurvatureRadiusFloor'_of_rebaseRoomAlone
    (regularStarBoxRebaseRoom_of_roomLebesgue hLeb)

end RicciFlow.Bamler.Structure
