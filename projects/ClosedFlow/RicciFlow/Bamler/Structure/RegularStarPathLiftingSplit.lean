/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RegularStarCaptureSubseqSplit
import RicciFlow.Bamler.Structure.ConvergenceChartCurvatureMarginProof

/-! # (S) and (L) of the subsequence-form capture over a shared path-lifting core

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Cl_rrm_conv_pt` (a) (l.4794–4806), citing
Bamler II, Theorems 9.21 and 9.31. The two children (S) `RegularStarUnscathedSubseqStatement` and
(L) `RegularStarChartCoverSubseqStatement` of `regularStarCaptureSubseq_of_children`
(`RegularStarCaptureSubseqSplit.lean`) share one core:

* (PL) `RegularStarPathLiftingCoreStatement`: along `σ ∘ ns`, a finite sub-atlas with compact
  pieces `Q_j × [α_j, β_j]` (`|Rm_{g^∞}| ≤ s'⁻²` there) such that, for large `k`, `X'_k` is regular
  and every point `y` of the stage slice ball `B(X'_k, s'')` survives in `ℛ^k` to every time `t'`
  of `[t_k - s''², t_k + s''²] ∩ I^k`, with `y(t')` a stage chart point `(ψ^j_k(p), t')`,
  `p ∈ Q_j`, `t' ∈ [α_j, β_j]` a relatively interior stage chart time.

(L) is a pure glue over (PL). (S) needs one more, generic child:

* (RC) `RegularSliceBallRelCompactOfChartsStatement`: a slice ball of `ℛ^o` covered at its own
  time by finitely many chart images of compact sets is relatively compact in its slice.

Main results:
* `regularStarChartCoverSubseq_of_pathLifting` : (L) ⇐ (PL);
* `regularStarUnscathedSubseq_of_pathLifting` : (S) ⇐ (PL) + (RC);
* `regularSliceBallRelCompactOfCharts` : (RC) proved;
* `nashRowLimitCurvatureRadiusFloor'_of_pathLifting` : B1-iii ⇐ (PL), with (Rm) the
  unconditional `convergenceChartCurvatureMargin` (J314).

Not used: `NashRowStarCoverStatement'`, `NashTransferCoreStatement'` consumers other than via
`nashTransferCore'`, B / B1 / B1-ii, `Lem_tdrrm` (g).
-/

set_option autoImplicit false
noncomputable section
open Set Filter
open DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness RicciFlow.Geometry
open Bamler Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Topology NNReal Manifold

universe u uE
namespace RicciFlow.Bamler.Structure

/-- **(PL) Finite sub-atlas and uniform lifting of slice paths**, with the hypotheses of
`RegularStarCaptureSubseqStatement`: for every subsequence `σ` there are `ns` and finitely many
atlas-form charts `K_j` along `σ ∘ ns` with compact pieces `Q_j × [α_j, β_j]` of their limit
charts, `|Rm_{g^∞}| ≤ s'⁻²` there, such that for large `k` the point `X'_k` is regular and every
`y ∈ B(X'_k, s'')` (slice ball of `ℛ^{σ(ns k)}`) survives in `ℛ^{σ(ns k)}` to every
`t' ∈ [t_k - s''², t_k + s''²] ∩ I^{σ(ns k)}`, with `y(t') = (K_j.chart k)(ψ^j_k(p), t')` for
some `j`, `p ∈ Q_j`, `t' ∈ [α_j, β_j]` a relatively interior stage chart time.

*Source.* Bamler III `Cl_rrm_conv_pt` (a), l.4794–4806; Bamler II Theorem 9.31 in the atlas form
`thm921_atlas_of_setting` ((a), (c)), Claim 9.21.1.

*Why true.* Fix `s'' < s₁ < s₂ < s'`. `cl P(z; s₁)` is compact and lies in `P(z; s₂) ⊆ ℛ*`
(`RegularUnscathed` at `z`), strictly below the top time; cover it by finitely many compact
chart boxes `Q_j × [α_j, β_j]` of atlas members along `σ ∘ ns` inside `P(z; s₂)` (relatively
interior limit times; `|Rm| ≤ s'⁻²` from `RegularCurvatureBound` at `z`). A `g^k_{t_k}`-path of
length `< s''` from `X'_k` lifts, through the `C⁰`-close stage metrics and the transitions of
Claim 9.21.1, to a `g^∞`-path of length `< s₁` from `x'_k → z`, so `B(X'_k, s'')` lies in the
stage image of `cl P(z; s₁)` at time `t_k`; stage charts have constant worldlines, and the limit
worldlines through `P(z; s₁)` stay in the boxes over `[t(z) - s₁², t(z) + s₁²]`, which contains
`[t_k - s''², t_k + s''²]` for large `k`.

*Size.* 200–300 lines (split first: finite sub-atlas extraction; slice path lifting; worldline
chaining across boxes). -/
def RegularStarPathLiftingCoreStatement : Prop :=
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
    ∀ s'' : ℝ, 0 < s'' → s'' < s' →
    ∀ σ : ℕ → ℕ, StrictMono σ → ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∃ (m : ℕ)
      (K : Fin m → ConvergenceChart (fun o => P (o.map (σ ∘ ns)))
        (C.reindex (Option.map (σ ∘ ns))) W)
      (Q : ∀ j, Set (K j).lim.Carrier) (α β : Fin m → ℝ),
      (∀ j, IsCompact (Q j)) ∧ (∀ j, Icc (α j) (β j) ⊆ (K j).lim.times) ∧
      (∀ j, ∀ s ∈ Icc (α j) (β j), ∀ p ∈ Q j,
        curvDerivNorm 0 ((K j).lim.metric s) p ≤ (s' ^ 2)⁻¹) ∧
      ∀ᶠ k in atTop, ∃ hX : X' (σ (ns k)) ∈ (P (some (σ (ns k)))).flow.regularPart,
        ∀ y ∈ (regularSpacetime hS.ordConnected_times hIn hS.regularPartsCompatible'
            (some (σ (ns k)))).sliceBall ⟨X' (σ (ns k)), hX⟩ s'',
        ∀ t' ∈ Icc (((X' (σ (ns k))).time : ℝ) - s'' ^ 2) ((X' (σ (ns k))).time + s'' ^ 2) ∩
            (P (some (σ (ns k)))).times,
          ∃ j, ∃ p ∈ Q j, t' ∈ Icc (α j) (β j) ∧ ∃ hs : t' ∈ ((K j).chart k).openTimes,
            ∃ w, (regularSpacetime hS.ordConnected_times hIn hS.regularPartsCompatible'
                (some (σ (ns k)))).SurvivesTo y t' w ∧
              (w : (P (some (σ (ns k)))).flow.SpaceTime) =
                ((K j).chart k).toSpaceTime ((K j).toCarrier k p, ⟨t', hs.1⟩)

/-- **(RC) A slice ball covered by finitely many compact chart images is relatively compact**:
if every point of the slice ball `B(x, r)` of `ℛ^o` is a chart point `(φ_j)(p, t(x))` with
`p ∈ Q_j` compact and `t(x)` a relatively interior time of `φ_j`, then the closure of
`B(x, r)` in the slice `ℛ^o_{t(x)}` is compact.

*Why true.* `p ↦ φ_j(p, t(x))` is continuous into the slice of `ℛ^o` (regular charts are
continuous into the regular part, and land in the slice), so `⋃_j φ_j(Q_j × {t(x)})` is compact
in the slice; the slice is Hausdorff (`ℛ^o` is), so the compact union is closed and contains the
closure of `B(x, r)`, a closed subset of a compact set.

*Size.* 40–80 lines (generic topology). -/
def RegularSliceBallRelCompactOfChartsStatement : Prop :=
  ∀ {I : Option ℕ → Set ℝ} (P : ∀ o, MetricFlowPair.{u} (I o))
    (hI : ∀ o, (P o).times.OrdConnected) (hIn : ∀ o, (P o).times.Nontrivial)
    (hcompat : RegularPartsCompatible P) (o : Option ℕ) (x : (P o).flow.SpaceTime)
    (hx : x ∈ (P o).flow.regularPart) (r : ℝ) {m : ℕ} (φ : Fin m → (P o).flow.RegularChart)
    (Q : ∀ j, Set (φ j).Carrier), (∀ j, IsCompact (Q j)) →
    (∀ y ∈ (regularSpacetime hI hIn hcompat o).sliceBall ⟨x, hx⟩ r, ∃ j, ∃ p ∈ Q j,
      ∃ hs : (x.time : ℝ) ∈ (φ j).openTimes,
        (y : (P o).flow.SpaceTime) = (φ j).toSpaceTime (p, ⟨x.time, hs.1⟩)) →
    IsCompact (closure (((↑) : (regularSpacetime hI hIn hcompat o).slice
        ((regularSpacetime hI hIn hcompat o).time ⟨x, hx⟩) → (P o).flow.regularPart) ⁻¹'
      (regularSpacetime hI hIn hcompat o).sliceBall ⟨x, hx⟩ r))

/-- **(RC) proved.** The finitely many chart images `φ_j(Q_j × {t(x)})` form a compact set of
regular points at time `t(x)`; its preimage in the slice of `ℛ^o` is compact and closed (`ℛ^o` is
Hausdorff) and contains the slice ball. -/
theorem regularSliceBallRelCompactOfCharts : RegularSliceBallRelCompactOfChartsStatement.{u} := by
  intro I P hI hIn hcompat o x hx r m φ Q hQ hcov
  have : T2Space (P o).flow.regularPart := (regularSpacetime hI hIn hcompat o).t2Space
  set S₀ : Set (P o).flow.SpaceTime := ⋃ j, ⋃ hs : (x.time : ℝ) ∈ (φ j).openTimes,
    (fun p => (φ j).toSpaceTime (p, ⟨x.time, hs.1⟩)) '' Q j with hS₀def
  have hS₀ : IsCompact S₀ := isCompact_iUnion fun j => isCompact_iUnion fun hs =>
    (hQ j).image ((φ j).isOpenEmbedding_toSpaceTime.continuous.comp
      (continuous_id.prodMk continuous_const))
  have hS₀reg : S₀ ⊆ (P o).flow.regularPart := by
    intro y hy
    simp only [hS₀def, mem_iUnion, mem_image] at hy
    obtain ⟨j, hs, p, -, rfl⟩ := hy
    exact ⟨φ j, hs.2, ⟨(p, ⟨x.time, hs.1⟩), rfl⟩⟩
  have hS₀time : ∀ y ∈ S₀, (y.time : ℝ) = x.time := by
    intro y hy
    simp only [hS₀def, mem_iUnion, mem_image] at hy
    obtain ⟨j, hs, p, -, rfl⟩ := hy
    rfl
  set S' : Set (P o).flow.regularPart := (↑) ⁻¹' S₀
  have hS' : IsCompact S' := Topology.IsEmbedding.subtypeVal.isCompact_iff.2 (by
    rw [Subtype.image_preimage_coe, inter_eq_right.2 hS₀reg]; exact hS₀)
  set T : Set ((regularSpacetime hI hIn hcompat o).slice
      ((regularSpacetime hI hIn hcompat o).time ⟨x, hx⟩)) := (↑) ⁻¹' S'
  have hT : IsCompact T := Topology.IsEmbedding.subtypeVal.isCompact_iff.2 (by
    rw [Subtype.image_preimage_coe, inter_eq_right.2 fun u hu => hS₀time u.1 hu]; exact hS')
  have hTc : IsClosed T := hS'.isClosed.preimage continuous_subtype_val
  refine hT.of_isClosed_subset isClosed_closure (closure_minimal ?_ hTc)
  intro u hu
  obtain ⟨j, p, hp, hs, heq⟩ := hcov u.1 hu
  change ((u.1 : (P o).flow.regularPart) : (P o).flow.SpaceTime) ∈ S₀
  rw [heq]
  exact mem_iUnion₂.2 ⟨j, hs, p, hp, rfl⟩

/-- **(L) ⇐ (PL).** A point `w` of `P(X'_k; s'')` is `y(t')` for some `y ∈ B(X'_k, s'')` and
`t' ∈ [t_k - s''², t_k + s''²]`; (PL) gives `y(t')` as a stage chart point of a piece, and
worldlines are unique (`SurvivesTo.unique`). -/
theorem regularStarChartCoverSubseq_of_pathLifting
    (hPL : RegularStarPathLiftingCoreStatement.{u}) :
    RegularStarChartCoverSubseqStatement.{u} := by
  intro I P A C W H hS hIn z θ hθ ha hb s' hs' hs'θ hun hcurv hsub X' hX' s'' hs'' hs''s' σ hσ
  obtain ⟨ns, hns, m, K, Q, α, β, hQ, hαβ, hlim, hev⟩ :=
    hPL P C W H hS hIn z θ hθ ha hb s' hs' hs'θ hun hcurv hsub X' hX' s'' hs'' hs''s' σ hσ
  refine ⟨ns, hns, m, K, Q, α, β, hQ, hαβ, hlim, ?_⟩
  filter_upwards [hev] with k ⟨hX, hk⟩
  intro w hw
  rw [regularParabolicBall, dite_eq_left hX] at hw
  obtain ⟨v, hv, rfl⟩ := hw
  obtain ⟨y, hy, t', ht', hyv⟩ :=
    (regularSpacetime hS.ordConnected_times hIn hS.regularPartsCompatible'
      (some (σ (ns k)))).mem_parabolicNbhd.1 hv
  obtain ⟨j, p, hp, hαβj, hs, v', hv', heq⟩ := hk y hy t' ⟨ht', hyv.mem_interval⟩
  refine ⟨j, p, hp, t', hαβj, hs, ?_⟩
  rw [← heq, hyv.unique hv']

/-- **(S) ⇐ (PL) + (RC).** Along the `ns` of (PL): survival on the window from (PL); relative
compactness of `B(X'_k, s'')` from (RC), since (PL) at `t' = t_k` (where `y(t_k) = y`) writes
every point of the ball as a stage chart point `(ψ^j_k(p), t_k)`, `p ∈ Q_j`, and `ψ^j_k(Q_j)` is
compact for large `k` (`ψ^j_k` is eventually a local diffeomorphism). -/
theorem regularStarUnscathedSubseq_of_pathLifting
    (hPL : RegularStarPathLiftingCoreStatement.{u})
    (hRC : RegularSliceBallRelCompactOfChartsStatement.{u}) :
    RegularStarUnscathedSubseqStatement.{u} := by
  intro I P A C W H hS hIn z θ hθ ha hb s' hs' hs'θ hun hcurv hsub X' hX' s'' hs'' hs''s' σ hσ
  obtain ⟨ns, hns, m, K, Q, α, β, hQ, -, -, hev⟩ :=
    hPL P C W H hS hIn z θ hθ ha hb s' hs' hs'θ hun hcurv hsub X' hX' s'' hs'' hs''s' σ hσ
  refine ⟨ns, hns, ?_⟩
  filter_upwards [hev, eventually_all.2 fun j => (K j).eventually_embedding] with k ⟨hX, hk⟩ hemb
  refine ⟨hX, hRC P hS.ordConnected_times hIn hS.regularPartsCompatible' (some (σ (ns k)))
    (X' (σ (ns k))) hX s'' (fun j => (K j).chart k) (fun j => (K j).toCarrier k '' Q j)
    (fun j => (hQ j).image (IsLocalDiffeomorph.contMDiff (hemb j).2.2).continuous) ?_, ?_⟩
  · intro y hy
    obtain ⟨j, p, hp, -, hs, v, hv, heq⟩ :=
      hk y hy (X' (σ (ns k))).time ⟨⟨by nlinarith, by nlinarith⟩, (X' (σ (ns k))).time.2⟩
    have hyt : (regularSpacetime hS.ordConnected_times hIn hS.regularPartsCompatible'
        (some (σ (ns k)))).time y = (X' (σ (ns k))).time := hy.1
    have hvy : v = y := by
      have h0 := (regularSpacetime hS.ordConnected_times hIn hS.regularPartsCompatible'
        (some (σ (ns k)))).survivesTo_self y
      rw [hyt] at h0
      exact hv.unique h0
    exact ⟨j, _, ⟨p, hp, rfl⟩, hs, by rw [← hvy, heq]⟩
  · intro y hy t' ht'
    obtain ⟨j, p, hp, -, hs, v, hv, -⟩ := hk y hy t' ht'
    exact hv.mem_survivalTimes

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]

/-- **B1-iii over (PL) alone**: `nashRowLimitCurvatureRadiusFloor'_of_captureChildren` with
(S) and (L) from the path-lifting core, (RC) proved and (Rm) the unconditional
`convergenceChartCurvatureMargin` (J314). -/
theorem nashRowLimitCurvatureRadiusFloor'_of_pathLifting
    (hPL : RegularStarPathLiftingCoreStatement.{u}) :
    NashRowLimitCurvatureRadiusFloorStatement'.{u} E :=
  nashRowLimitCurvatureRadiusFloor'_of_captureChildren
    (regularStarUnscathedSubseq_of_pathLifting hPL regularSliceBallRelCompactOfCharts)
    (regularStarChartCoverSubseq_of_pathLifting hPL) convergenceChartCurvatureMargin

end RicciFlow.Bamler.Structure
