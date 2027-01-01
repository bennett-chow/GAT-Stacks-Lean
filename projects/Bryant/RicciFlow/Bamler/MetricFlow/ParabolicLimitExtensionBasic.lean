/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ParabolicLimitIdentificationLocal

/-!
# Theorem 9.24, lane B6: the forward time `T*`, the own stage, and `R*` along subsequences

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, §9.4, the proof
of Theorem 9.24 (`Thm_conv_parab_nbhd`), TeX `synthflow31-arxiv-2.tex` l.6232–6273. Lane B6
(with B6a), checkpoint B6-1: the basic definitions and lemmas of the B6 plan (§1.4: D1, D2, 0b,
0c).

## Main definitions

- `RicciFlowSpacetime.unscathedTime` (D1): the forward time `T*` of Theorem 9.24, read
  intrinsically in a Ricci flow spacetime (for B6, `R^∞`). It is the supremum of the
  `T ∈ (0, T⁺]` such that `t(x) + T` is at most every upper bound of `I` (the paper's replacement
  of `T⁺` by `sup I^∞ - t(x_∞)`, l.6229–6230, whether or not `sup I^∞` is attained) and
  `P°(x; D, -T⁻, T)` is unscathed (l.6264–6266). It depends on the spacetime only, so it is the
  same for every subsequence of the sequence `X^i` (B6a, l.6269–6271).
- `ParabolicStage.ownStage` (D2): a parabolic stage read as a stage of its own subsequence, over
  the reindexed family `P ∘ Option.map sub`, with subsequence `id`. Claim 9.24.1 (B4ab) asks `hR`
  in `R*` of the stage's own setting; applied to `(St.reindex ψ hψ).ownStage`, it accepts a region
  in `R*` of the subsequence `St.sub ∘ ψ` only (the paper's convention that `R*` is `R*` of the
  current subsequence, l.6236–6238).

## Main results

- `unscathedTime_le`, `unscathedTime_nonneg`, `le_unscathedTime`, `unscathedTime_pos`,
  `time_add_unscathedTime_le`, `isOpenUnscathed_unscathedTime`: `0 ≤ T* ≤ T⁺`, every admissible
  `T` is at most `T*` (so `T* > 0` as soon as one `P°` of positive height is unscathed), the cap
  `t(x) + T* ≤ s` for every upper bound `s` of `I`, and `P°(x; D, -T⁻, T*)` is unscathed when
  `T* > 0` (the supremum is attained).
- `unscathedTime_reindex` (B6a): `T*` of a reindexed sequence is `T*` of the sequence (`rfl`).
- `openParabolicNbhd_mono`, `IsOpenUnscathed.mono` (0c): monotonicity in `D` and `T⁻`.
- `ParabolicStage.ownStage_limit`, `ownStage_sub`, `ownStage_chart`, `ownStage_toCarrier`, and
  `ParabolicStage.ownStage_pointConvergesWithin` (the hypothesis `hconv` of B4ab for the own
  stage).
- `smoothSet_reindex_subset_comp` (0b): `R*` of `σ` lies in `R*` of `σ ∘ κ`, in the flat form of
  the reindexed correspondence (the base case, from `C` itself, is
  `smoothSet_subset_comp_strictMono`).

## Labels

`unscathedTime` and `ownStage` are **D** (data constructions, no hypotheses). Every lemma is
**P**. No C, no K.
-/

open Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

universe u v

namespace RicciFlow.Geometry.RicciFlowSpacetime

variable {I : Set ℝ} {𝓜 : Type u} [TopologicalSpace 𝓜] (𝓢 : RicciFlowSpacetime I 𝓜)

/-- **The forward time `T*` of Theorem 9.24** (D1; B6a's intrinsic form, TeX l.6264–6273): the
supremum of the `T ∈ (0, T⁺]` with `t(x) + T` at most every upper bound of `I` such that
`P°(x; D, -T⁻, T)` is unscathed; `0` if there is none. The cap is the paper's replacement of `T⁺`
by `sup I^∞ - t(x_∞)` (l.6229–6230), in both cases: if `I` has a greatest element `tm` it reads
`t(x) + T ≤ tm`; if `I` is bounded above without a greatest element it reads
`t(x) + T ≤ sup I` (`IsOpenUnscathed` sees only the times of `I`, so without the cap `T*` could
exceed `sup I - t(x)`); if `I` is unbounded above it is vacuous. `T*` depends only on the
spacetime (`R^∞`), not on the sequence: this is the subsequence independence of `T*`
(l.6269–6271, `unscathedTime_reindex`). By definition this is the largest admissible height; the
paper's `T*` is the strong-maximum-principle time of `v′` (l.6265). The two agree up to the stage
top: on a stage with top `b`, a vanishing time `T_s ≤ b` of `v′` is `min(b, T*)`
(`ParabolicStage.vanishingTime_eq_min_unscathedTime`, `ParabolicLimitExtensionStage`), so
`T_s = T*` when `T_s < b`. Under B6.S's hypotheses (Theorem 9.24's setting), a stage with
`b > T*` exists when `T* < T⁺` and `t(x) + T*` is below a time of `I` (B6.S,
`exists_stage_gt_unscathedTime`). The strong maximum principle time gives an
unscathed `P°`, and Theorem 9.24(a) rules out a larger height (reviews R-AIR26 A1,
R-AIR30 A2). -/
def unscathedTime (x : 𝓜) (D Tm Tp : ℝ) : ℝ :=
  sSup {T | T ∈ Ioc 0 Tp ∧ (∀ s ∈ upperBounds I, 𝓢.time x + T ≤ s) ∧
    𝓢.IsOpenUnscathed x D Tm T}

/-- **`T* ≤ T⁺`** (B6, D1 API). -/
theorem unscathedTime_le (x : 𝓜) {D Tm Tp : ℝ} (hTp : 0 ≤ Tp) :
    𝓢.unscathedTime x D Tm Tp ≤ Tp := by
  unfold unscathedTime
  rcases eq_empty_or_nonempty {T | T ∈ Ioc 0 Tp ∧ (∀ s ∈ upperBounds I, 𝓢.time x + T ≤ s) ∧
    𝓢.IsOpenUnscathed x D Tm T} with h | h
  · rw [h, Real.sSup_empty]
    exact hTp
  · exact csSup_le h fun T hT => hT.1.2

/-- **`T* ≥ 0`** (B6, D1 API). -/
theorem unscathedTime_nonneg (x : 𝓜) (D Tm Tp : ℝ) : 0 ≤ 𝓢.unscathedTime x D Tm Tp :=
  Real.sSup_nonneg fun _ hT => hT.1.1.le

/-- **The cap: `t(x) + T*` is at most every upper bound of `I`** (B6, D1 API; the paper's
`t(x_∞) + T⁺ ≤ sup I^∞` after its replacement of `T⁺`, TeX l.6229–6230). For a greatest element
`tm` of `I`, apply it to `htm.2`. -/
theorem time_add_unscathedTime_le (x : 𝓜) (D Tm Tp : ℝ) {s : ℝ} (hs : s ∈ upperBounds I) :
    𝓢.time x + 𝓢.unscathedTime x D Tm Tp ≤ s := by
  unfold unscathedTime
  rcases eq_empty_or_nonempty {T | T ∈ Ioc 0 Tp ∧ (∀ s ∈ upperBounds I, 𝓢.time x + T ≤ s) ∧
    𝓢.IsOpenUnscathed x D Tm T} with h | h
  · rw [h, Real.sSup_empty, add_zero]
    exact hs (𝓢.time_mem x)
  · have := csSup_le h fun T hT => le_sub_iff_add_le'.2 (hT.2.1 s hs)
    linarith

variable {𝓢}

/-- **Every admissible height is at most `T*`** (B6, D1 API): if `0 < T ≤ T⁺`, `t(x) + T` is at
most every upper bound of `I` and `P°(x; D, -T⁻, T)` is unscathed, then `T ≤ T*`. -/
theorem le_unscathedTime {x : 𝓜} {D Tm Tp T : ℝ} (hT : T ∈ Ioc 0 Tp)
    (hcap : ∀ s ∈ upperBounds I, 𝓢.time x + T ≤ s) (hU : 𝓢.IsOpenUnscathed x D Tm T) :
    T ≤ 𝓢.unscathedTime x D Tm Tp :=
  le_csSup ⟨Tp, fun _ h => h.1.2⟩ ⟨hT, hcap, hU⟩

/-- **`T* > 0` from one unscathed `P°` of positive height** (B6, D1 API). -/
theorem unscathedTime_pos {x : 𝓜} {D Tm Tp T : ℝ} (hT : T ∈ Ioc 0 Tp)
    (hcap : ∀ s ∈ upperBounds I, 𝓢.time x + T ≤ s) (hU : 𝓢.IsOpenUnscathed x D Tm T) :
    0 < 𝓢.unscathedTime x D Tm Tp :=
  hT.1.trans_le (le_unscathedTime hT hcap hU)

/-- **The supremum is attained** (B6, D1 API): if `T* > 0`, then `P°(x; D, -T⁻, T*)` is
unscathed. The compactness clause does not depend on the height, and every time before
`t(x) + T*` is before `t(x) + T` for an admissible `T`. -/
theorem isOpenUnscathed_unscathedTime {x : 𝓜} {D Tm Tp : ℝ}
    (hpos : 0 < 𝓢.unscathedTime x D Tm Tp) :
    𝓢.IsOpenUnscathed x D Tm (𝓢.unscathedTime x D Tm Tp) := by
  set S := {T | T ∈ Ioc 0 Tp ∧ (∀ s ∈ upperBounds I, 𝓢.time x + T ≤ s) ∧
    𝓢.IsOpenUnscathed x D Tm T}
  have hT : 𝓢.unscathedTime x D Tm Tp = sSup S := rfl
  have hne : S.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    rw [hT, h, Real.sSup_empty] at hpos
    exact lt_irrefl _ hpos
  obtain ⟨T₀, hT₀⟩ := hne
  refine ⟨hT₀.2.2.1, fun y hy s hs => ?_⟩
  have hlt : s - 𝓢.time x < sSup S := by
    rw [← hT]
    linarith [hs.1.2]
  obtain ⟨T, hTS, hsT⟩ := exists_lt_of_lt_csSup ⟨T₀, hT₀⟩ hlt
  exact hTS.2.2.2 y hy ⟨⟨hs.1.1, by linarith⟩, hs.2⟩

/-- **`P°` is monotone in the radius and the backward time** (B6.0c). -/
theorem openParabolicNbhd_mono {x : 𝓜} {D D' Tm Tm' Tp : ℝ} (hD : D' ≤ D) (hm : Tm' ≤ Tm) :
    𝓢.openParabolicNbhd x D' Tm' Tp ⊆ 𝓢.openParabolicNbhd x D Tm Tp := by
  rintro z ⟨hz, h1, h2⟩
  obtain ⟨y, hy, t', ht', hyz⟩ := 𝓢.mem_parabolicNbhd.1 hz
  exact ⟨𝓢.mem_parabolicNbhd.2 ⟨y, 𝓢.sliceBall_mono x hD hy, t', ⟨by linarith [ht'.1], ht'.2⟩,
    hyz⟩, by linarith, h2⟩

/-- **Unscathedness of `P°` is inherited by smaller radii and backward times** (B6.0c). -/
theorem IsOpenUnscathed.mono {x : 𝓜} {D D' Tm Tm' Tp : ℝ} (h : 𝓢.IsOpenUnscathed x D Tm Tp)
    (hD : D' ≤ D) (hm : Tm' ≤ Tm) : 𝓢.IsOpenUnscathed x D' Tm' Tp :=
  ⟨fun D'' hD'' => h.1 D'' (lt_of_lt_of_le hD'' hD), fun y hy =>
    (inter_subset_inter_left _ (Ioo_subset_Ioo_left (by linarith))).trans
      (h.2 y (𝓢.sliceBall_mono x hD hy))⟩

end RicciFlow.Geometry.RicciFlowSpacetime

namespace Bamler.MetricFlow.SmoothConvergence

open RicciFlow.Geometry

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ}
  {hI : ∀ o, (P o).times.OrdConnected} {hIn : ∀ o, (P o).times.Nontrivial}
  {hcompat : RegularPartsCompatible P} {xs : ∀ n, (P (some n)).flow.SpaceTime}
  {D Tm Tp a b r : ℝ}

/-- **B6a: `T*` does not depend on the subsequence** (TeX l.6269–6271). Reindexing the sequence
along any `σ` leaves `R^∞` and its time set unchanged, so `T*` of a point of `R^∞` is the same
term for the family `P ∘ Option.map σ` as for `P`. -/
theorem unscathedTime_reindex (σ : ℕ → ℕ) (x : (P none).flow.regularPart) :
    (regularSpacetime (P := fun o => P (o.map σ)) (fun o => hI (o.map σ))
        (fun o => hIn (o.map σ)) (fun o => hcompat (o.map σ)) none).unscathedTime x D Tm Tp =
      (regularSpacetime hI hIn hcompat none).unscathedTime x D Tm Tp :=
  rfl

/-- **A stage as a stage of its own subsequence** (B6, D2; TeX l.6236–6242): the same data over
the reindexed family `P ∘ Option.map St.sub`, the points `x_{sub k}`, with subsequence `id`.
Claim 9.24.1 (B4ab), whose `hR` is `R*` of the stage's own setting, is applied to
`(St.reindex ψ hψ).ownStage` when the region lies in `R*` of the subsequence `St.sub ∘ ψ` only.
Every field is the field of `St` (definitional). -/
def ParabolicStage.ownStage (St : ParabolicStage hI hIn hcompat xs D Tm Tp a b r) :
    ParabolicStage (P := fun o => P (o.map St.sub)) (fun o => hI (o.map St.sub))
      (fun o => hIn (o.map St.sub)) (fun o => hcompat (o.map St.sub)) (fun k => xs (St.sub k))
      D Tm Tp a b r where
  sub := id
  strictMono_sub := strictMono_id
  dim := St.dim
  Q := St.Q
  domain := St.domain
  center := St.center
  center_mem := St.center_mem
  isCompact_closure_domain := St.isCompact_closure_domain
  limit := St.limit
  isRicciFlowOn_limit := St.isRicciFlowOn_limit
  mem_regularPart k := St.mem_regularPart k
  chart k := St.chart k
  toCarrier k := St.toCarrier k
  times_mem k := St.times_mem k
  injective k := St.injective k
  isLocalDiffeomorph k := St.isLocalDiffeomorph k
  center_eq k := St.center_eq k
  metric_tendsto := St.metric_tendsto
  image_subset k := St.image_subset k
  capture k := St.capture k
  ball := St.ball

/-- The own stage has the same limit flow (B6, D2 API). -/
@[simp] theorem ParabolicStage.ownStage_limit
    (St : ParabolicStage hI hIn hcompat xs D Tm Tp a b r) : St.ownStage.limit = St.limit :=
  rfl

/-- The subsequence of the own stage is the identity (B6, D2 API). -/
@[simp] theorem ParabolicStage.ownStage_sub (St : ParabolicStage hI hIn hcompat xs D Tm Tp a b r) :
    St.ownStage.sub = id :=
  rfl

/-- The charts of the own stage are those of the stage (B6, D2 API). -/
@[simp] theorem ParabolicStage.ownStage_chart
    (St : ParabolicStage hI hIn hcompat xs D Tm Tp a b r) (k : ℕ) :
    St.ownStage.chart k = St.chart k :=
  rfl

/-- The maps into the chart manifolds of the own stage are those of the stage (B6, D2 API). -/
@[simp] theorem ParabolicStage.ownStage_toCarrier
    (St : ParabolicStage hI hIn hcompat xs D Tm Tp a b r) (k : ℕ) (q : St.domain) :
    St.ownStage.toCarrier k q = St.toCarrier k q :=
  rfl

/-- **The convergence `x_n → x_∞` along the stage's own subsequence** (B6, D2 API; TeX
l.6236–6238): the hypothesis `hconv` of B4ab (`claim9241_ab`, `exists_limitIdentification`) for
`St.ownStage`, in its own setting `C.reindex (Option.map St.sub)`. -/
theorem ParabolicStage.ownStage_pointConvergesWithin
    (St : ParabolicStage hI hIn hcompat xs D Tm Tp a b r) {xInf : (P none).flow.SpaceTime}
    (hconv : C.PointConvergesWithin (fun o => (extend xInf xs o).time)
      (fun o => (extend xInf xs o).point) J) :
    (C.reindex (Option.map St.sub)).PointConvergesWithin
      (fun o => (extend (P := fun o => P (o.map St.sub)) xInf (fun k => xs (St.sub k)) o).time)
      (fun o => (extend (P := fun o => P (o.map St.sub)) xInf (fun k => xs (St.sub k)) o).point)
      J :=
  (pointConvergesWithin_congr (extend_comp St.sub xInf xs) J).mp
    (hconv.comp_strictMono St.strictMono_sub)

/-- **`R*` grows along further subsequences, flat form** (B6.0b; TeX l.6236–6238: in the proof,
`R*` is `R*` of the current subsequence). Every point of `R*` along `σ` is a point of `R*` along
`σ ∘ κ`, both read in the flat reindexed correspondences `C.reindex (Option.map _)`. The witness
along `σ ∘ κ` is that along `σ` restricted to `κ` (`isSmoothAt_comp_strictMono`), with the
convergence converted to the flat form (`pointConvergesWithin_reindex_comp`). -/
theorem smoothSet_reindex_subset_comp {σ κ : ℕ → ℕ} (hκ : StrictMono κ) :
    smoothSet (P := fun o => P (o.map σ)) (C.reindex (Option.map σ)) J
        (fun o => hI (o.map σ)) (fun o => hIn (o.map σ)) (fun o => hcompat (o.map σ)) ⊆
      smoothSet (P := fun o => P (o.map (σ ∘ κ))) (C.reindex (Option.map (σ ∘ κ))) J
        (fun o => hI (o.map (σ ∘ κ))) (fun o => hIn (o.map (σ ∘ κ)))
        (fun o => hcompat (o.map (σ ∘ κ))) := by
  rintro x ⟨w⟩
  have hκt := hκ.tendsto_atTop
  refine ⟨{ scale := w.scale
            scale_pos := w.scale_pos
            point := fun k => w.point (κ k)
            converges := pointConvergesWithin_reindex_comp hκ w.converges
            regular := hκt.eventually w.regular
            unscathed := hκt.eventually w.unscathed
            curvature := hκt.eventually w.curvature
            volume := lt_of_lt_of_le w.volume hκt.liminf_le_liminf_comp
            terminal := fun ht => ?_ }⟩
  obtain ⟨hd, hnv⟩ := (w.terminal ht).comp_strictMono w.scale_pos w.regular hκ
  exact ⟨hd, hnv⟩

end Bamler.MetricFlow.SmoothConvergence
