/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ConvergenceChartAtlas

/-!
# Theorem 9.21 of Bamler II, sub-subsequence form (ConeALE input #1)

Bamler, *Compactness theory of the space of super Ricci flows*, arXiv 2008.09298v2 Theorem 9.31
(`Thm_smooth_convergence`, `synthflow31-arxiv-2.tex` l.5430–5455, proof l.6018–6186) = journal
(Inventiones 2023) Theorem 9.21: along a further subsequence of every subsequence there is an
exhaustion `U_1 ⊂ U_2 ⊂ …` of `R*_{<top} = R* ∩ X^∞_{< sup I^∞}` by open sets and time-preserving
injective maps `ψ_n : U_n → V_n ⊆ R^n` onto open sets, with (a) (metric and `∂_t` lines, read in
every chart along every further subsequence), (c), (e) and (f).

`bamComp_thm_9_21_subseq_Statement` is the text of `ConeALE.BamComp.bamComp_thm_9_21_subseq`
(ConeALE `084722a`, `ConeALE/External/Bamler/BamComp.lean` l.129–210; copied in
the project notes §1), with the theorem
header turned into `∀ …,` (same binders, quantifier order and universes). One adaptation: the
binder `hS` is written `_hS`, since in a `∀` it is not referenced and the build is `--wfail`
(α-equivalent). No name needed adapting: every object it uses is in `SmoothConvergence` /
`ConvergenceChart`.

## Route

`bamComp_thm_9_21_subseq_of_children` follows the proof of l.6018–6186: the atlas
(`thm921_atlas_of_setting_isOpen`, proved, hypothesis-free) is taken once along `σ ∘ ns`; the
child (G) glues it into one exhaustion `(U, V, ψ)` along the same `σ ∘ ns` (the centre-of-mass
step of l.6036–6100), with (a) for every atlas member; the children (A), (C) and (EF) read (a) for
every chart along every further subsequence, (c), and (e)–(f) off the glued maps. The atlas and
the glued maps are obtained once and passed to (A), (C), (EF) as data.
-/

open Set Filter Topology
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

universe u v

namespace Bamler.MetricFlow.SmoothConvergence

/-- **Bamler II Theorem 9.21, sub-subsequence form** (arXiv v2 Theorem 9.31; ConeALE's
`bamComp_thm_9_21_subseq` at `084722a`, verbatim with the header turned into `∀ …,`). -/
def bamComp_thm_9_21_subseq_Statement : Prop :=
  ∀ {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)}
    {A : Set ℝ} {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ}
    {H : ℝ≥0} (_hS : Setting P C J H)
    (hI : ∀ o, (P o).times.OrdConnected) (hIn : ∀ o, (P o).times.Nontrivial)
    (hcompat : RegularPartsCompatible P),
    ∀ σ : ℕ → ℕ, StrictMono σ → ∃ ns : ℕ → ℕ, StrictMono ns ∧
      ∃ (U : ℕ → Set (P none).flow.SpaceTime)
        (V : ∀ n : ℕ, Set (P (some (σ (ns n)))).flow.SpaceTime)
        (ψ : ∀ n : ℕ, ↥(U n) → (P (some (σ (ns n)))).flow.SpaceTime),
        -- the exhaustion `U_1 ⊂ U_2 ⊂ … ⊂ R*_{<top}`, `⋃ U_i = R*_{<top}`, `U_i` open
        Monotone U ∧
        (⋃ n, U n) = smoothSet C J hI hIn hcompat ∩ {z | ∃ s ∈ I none, (z.time : ℝ) < s} ∧
        (∀ n, IsOpen (U n)) ∧
        -- `V_i ⊂ R^i` open, `ψ_i : U_i → V_i` bijective and time-preserving
        (∀ n, IsOpen (V n) ∧ V n ⊆ (P (some (σ (ns n)))).flow.regularPart) ∧
        (∀ n, Function.Injective (ψ n) ∧ range (ψ n) = V n) ∧
        (∀ n (z : ↥(U n)), ((ψ n z).time : ℝ) = ((z : (P none).flow.SpaceTime).time : ℝ)) ∧
        -- (a), metric and `∂_t` lines, read in every atlas member along every further
        -- subsequence: `ψ_{κ k} ∘ lim = Ψ^K_k ∘ (Ω_k, t)` with `Ω_k → pr₂` in `C^∞_loc`
        (∀ κ : ℕ → ℕ, StrictMono κ →
          ∀ K : ConvergenceChart (fun o => P (o.map (σ ∘ ns ∘ κ)))
              (C.reindex (Option.map (σ ∘ ns ∘ κ))) J,
            range K.lim.toSpaceTime ⊆
              smoothSet C J hI hIn hcompat ∩ {z | ∃ s ∈ I none, (z.time : ℝ) < s} →
            ∃ (W : ℕ → Set (ℝ × K.lim.Carrier)) (Ω : ℕ → ℝ × K.lim.Carrier → K.lim.Carrier),
              (∀ k, IsOpen (W k)) ∧
              (∀ L : Set (ℝ × K.lim.Carrier), IsCompact L →
                L ⊆ {z | z.1 ∈ interior K.lim.times} → ∀ᶠ k in atTop, L ⊆ W k) ∧
              (∀ᶠ k in atTop,
                ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 K.lim.dim)) (𝓡 K.lim.dim) ∞ (Ω k) (W k) ∧
                ∀ z ∈ W k, ∃ (h : z.1 ∈ K.lim.times)
                  (hU : K.lim.toSpaceTime (z.2, ⟨z.1, h⟩) ∈ U (κ k))
                  (h' : z.1 ∈ (K.chart k).times),
                  ψ (κ k) ⟨K.lim.toSpaceTime (z.2, ⟨z.1, h⟩), hU⟩ =
                    (K.chart k).toSpaceTime (K.toCarrier k (Ω k z), ⟨z.1, h'⟩)) ∧
              ∀ f : K.lim.Carrier → ℝ, ContMDiff (𝓡 K.lim.dim) 𝓘(ℝ, ℝ) ∞ f →
                CInfLocConvergesOn (n := K.lim.dim) {z | z.1 ∈ interior K.lim.times}
                  (fun k z => f (Ω k z)) (fun z => f z.2)) ∧
        -- (c): `x_i → x_∞ ∈ R*` within `C` iff `x_i ∈ V_i` eventually and `ψ_i⁻¹(x_i) → x_∞`
        (∀ x : (P none).flow.SpaceTime,
          x ∈ smoothSet C J hI hIn hcompat ∩ {z | ∃ s ∈ I none, (z.time : ℝ) < s} →
          ∀ xs : ∀ n : ℕ, (P (some (σ (ns n)))).flow.SpaceTime,
            (C.reindex (Option.map (σ ∘ ns))).PointConvergesWithin
                (fun o => (extend (P := fun o => P (o.map (σ ∘ ns))) x xs o).time)
                (fun o => (extend (P := fun o => P (o.map (σ ∘ ns))) x xs o).point) J ↔
              ∃ y : ℕ → (P none).flow.SpaceTime,
                (∀ᶠ n in atTop, ∃ h : y n ∈ U n, ψ n ⟨y n, h⟩ = xs n) ∧
                Tendsto y atTop (𝓝 x)) ∧
        -- (e): `ψ_i^* K^i(x_i; ·) → K^∞(x_∞; ·)` in `C^∞_loc` on `R*_{<top}`, chartwise
        (∀ (x : (P none).flow.SpaceTime) (xs : ∀ n : ℕ, (P (some (σ (ns n)))).flow.SpaceTime),
          (C.reindex (Option.map (σ ∘ ns))).PointConvergesWithin
              (fun o => (extend (P := fun o => P (o.map (σ ∘ ns))) x xs o).time)
              (fun o => (extend (P := fun o => P (o.map (σ ∘ ns))) x xs o).point) J →
          ∀ φ : (P none).flow.RegularChart,
            CInfLocConvergesOn (n := φ.dim)
              {z | z.1 ∈ interior φ.times ∧ z.1 < (x.time : ℝ) ∧ ∃ h : z.1 ∈ φ.times,
                φ.toSpaceTime (z.2, ⟨z.1, h⟩) ∈
                  smoothSet C J hI hIn hcompat ∩ {z | ∃ s ∈ I none, (z.time : ℝ) < s}}
              (fun n => pullFun φ id (fun y => open scoped Classical in
                if h : y ∈ U n then
                  (P (some (σ (ns n)))).flow.regularPartHeatKernel (xs n) (ψ n ⟨y, h⟩)
                else 0))
              (pullFun φ id ((P none).flow.regularPartHeatKernel x))) ∧
        -- (f): `v'_i ∘ ψ_i → v'_∞` in `C^∞_loc` on `R*_{<top}`, chartwise (pinned shape)
        (∀ T : Option ℕ → ℝ, Tendsto (fun n => T (some n)) atTop (𝓝 (T none)) →
          ∀ (μ : ∀ o, ((P (o.map (σ ∘ ns))).flow.restrict
              (inter_subset_left : (P (o.map (σ ∘ ns))).times ∩ Iio (T o) ⊆
                (P (o.map (σ ∘ ns))).times)).ConjugateHeatFlow)
            (w : ∀ o, (P (o.map (σ ∘ ns))).flow.SpaceTime → ℝ) (J₀ : Set ℝ),
            (C.reindex (Option.map (σ ∘ ns))).ConjugateFlowConvergesWithinOnCompacts
              (fun o => (P (o.map (σ ∘ ns))).times ∩ Iio (T o)) (fun _ => inter_subset_left)
              μ J₀ →
            (∀ o, IsChartDensityBefore (P (o.map (σ ∘ ns))).flow (T o) (μ o) (w o)) →
            ∀ φ : (P none).flow.RegularChart,
              CInfLocConvergesOn (n := φ.dim)
                {z | z.1 ∈ interior φ.times ∧ z.1 < T none ∧ ∃ h : z.1 ∈ φ.times,
                  φ.toSpaceTime (z.2, ⟨z.1, h⟩) ∈
                    smoothSet C J hI hIn hcompat ∩ {z | ∃ s ∈ I none, (z.time : ℝ) < s}}
                (fun n => pullFun φ id (fun y => open scoped Classical in
                  if h : y ∈ U n then w (some n) (ψ n ⟨y, h⟩) else 0))
                (pullFun φ id (w none)))

/-! ## Clause shapes (definitions, label D)

Statement shapes of parts of the conclusion, for the children below; each is the corresponding
text of `bamComp_thm_9_21_subseq_Statement`, verbatim. -/

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}

/-- **The open atlas along `σ ∘ ns`**: the conclusion of `thm921_atlas_of_setting_isOpen` for a
given further subsequence `ns` and family `K` (cover of `R*_{<top}`, local finiteness, Claim 9.21.1,
Theorem 9.21(b), (d), open chart times). Definition (D). -/
def Thm921OpenAtlas (C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A) (J : Set ℝ)
    (hI : ∀ o, (P o).times.OrdConnected) (hIn : ∀ o, (P o).times.Nontrivial)
    (hcompat : RegularPartsCompatible P) (σ ns : ℕ → ℕ) {ι : Type}
    (K : ι → ConvergenceChart (fun o => P (o.map (σ ∘ ns)))
      (C.reindex (Option.map (σ ∘ ns))) J) : Prop :=
  (⋃ α, range (K α).lim.toSpaceTime) =
      smoothSet C J hI hIn hcompat ∩ {z | ∃ s ∈ I none, (z.time : ℝ) < s} ∧
    LocallyFinite (fun α => (Subtype.val :
      ↥(smoothSet C J hI hIn hcompat ∩ {z | ∃ s ∈ I none, (z.time : ℝ) < s}) → _) ⁻¹'
        range (K α).lim.toSpaceTime) ∧
    (∀ α β, TransitionsTendstoId (K α) (K β)) ∧
    (∀ α β, HeatKernelPairTendsto (K α) (K β)) ∧
    (∀ α, TimewiseTendsto (K α)) ∧
    ∀ α, IsOpen (K α).lim.times

/-- **The exhaustion lines of Theorem 9.21** for `(U, V, ψ)` along `σ ∘ ns`: `U` monotone, open,
with union `R*_{<top}`; `V n` open in `R^{σ(ns n)}`; `ψ n : U n → V n` bijective and
time-preserving. Verbatim from the Statement. Definition (D). -/
def Thm921Exhaustion (C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A) (J : Set ℝ)
    (hI : ∀ o, (P o).times.OrdConnected) (hIn : ∀ o, (P o).times.Nontrivial)
    (hcompat : RegularPartsCompatible P) (σ ns : ℕ → ℕ) (U : ℕ → Set (P none).flow.SpaceTime)
    (V : ∀ n : ℕ, Set (P (some (σ (ns n)))).flow.SpaceTime)
    (ψ : ∀ n : ℕ, ↥(U n) → (P (some (σ (ns n)))).flow.SpaceTime) : Prop :=
  Monotone U ∧
    (⋃ n, U n) = smoothSet C J hI hIn hcompat ∩ {z | ∃ s ∈ I none, (z.time : ℝ) < s} ∧
    (∀ n, IsOpen (U n)) ∧
    (∀ n, IsOpen (V n) ∧ V n ⊆ (P (some (σ (ns n)))).flow.regularPart) ∧
    (∀ n, Function.Injective (ψ n) ∧ range (ψ n) = V n) ∧
    (∀ n (z : ↥(U n)), ((ψ n z).time : ℝ) = ((z : (P none).flow.SpaceTime).time : ℝ))

/-- **Theorem 9.21(a) for one chart `K` along `σ ∘ ns ∘ κ`**, read against the glued maps `ψ`:
`ψ_{κ k} ∘ K.lim = K.chart k ∘ (K.toCarrier k ∘ Ω_k, t)` on open sets `W k` eventually containing
every compact of the interior chart times, with `Ω_k` smooth there and `Ω_k → pr₂` in `C^∞_loc`.
Verbatim from the Statement (the body after `range K.lim.toSpaceTime ⊆ R*_{<top} →`).
Definition (D). -/
def Thm921ClauseAAt {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ}
    (σ ns : ℕ → ℕ) {U : ℕ → Set (P none).flow.SpaceTime}
    (ψ : ∀ n : ℕ, ↥(U n) → (P (some (σ (ns n)))).flow.SpaceTime) (κ : ℕ → ℕ)
    (K : ConvergenceChart (fun o => P (o.map (σ ∘ ns ∘ κ)))
      (C.reindex (Option.map (σ ∘ ns ∘ κ))) J) : Prop :=
  ∃ (W : ℕ → Set (ℝ × K.lim.Carrier)) (Ω : ℕ → ℝ × K.lim.Carrier → K.lim.Carrier),
    (∀ k, IsOpen (W k)) ∧
    (∀ L : Set (ℝ × K.lim.Carrier), IsCompact L →
      L ⊆ {z | z.1 ∈ interior K.lim.times} → ∀ᶠ k in atTop, L ⊆ W k) ∧
    (∀ᶠ k in atTop,
      ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 K.lim.dim)) (𝓡 K.lim.dim) ∞ (Ω k) (W k) ∧
      ∀ z ∈ W k, ∃ (h : z.1 ∈ K.lim.times)
        (hU : K.lim.toSpaceTime (z.2, ⟨z.1, h⟩) ∈ U (κ k))
        (h' : z.1 ∈ (K.chart k).times),
        ψ (κ k) ⟨K.lim.toSpaceTime (z.2, ⟨z.1, h⟩), hU⟩ =
          (K.chart k).toSpaceTime (K.toCarrier k (Ω k z), ⟨z.1, h'⟩)) ∧
    ∀ f : K.lim.Carrier → ℝ, ContMDiff (𝓡 K.lim.dim) 𝓘(ℝ, ℝ) ∞ f →
      CInfLocConvergesOn (n := K.lim.dim) {z | z.1 ∈ interior K.lim.times}
        (fun k z => f (Ω k z)) (fun z => f z.2)

/-! ## The children -/

/-- **(G) Gluing the atlas into one exhaustion** (Bamler II arXiv v2 Theorem 9.31 = journal 9.21,
proof l.6036–6100: the countable locally finite cover, "after possibly shrinking", the
centre-of-mass gluing of the maps `ψ^α_i` and the choice of `U_i`). Given the open atlas `K` along
`σ ∘ ns` of `thm921_atlas_of_setting_isOpen`, there are `(U, V, ψ)` along the SAME `σ ∘ ns` with the
exhaustion lines and clause (a) for every atlas member (along `κ = id`).

Why true: `R*_{<top}` is σ-compact (a countable union of chart images), so it has an exhaustion
by open sets with compact closure; on a fixed compact, Claim 9.21.1 (`TransitionsTendstoId`, `C⁰`,
upgraded to `C^∞` by the metric lines `metric_tendsto` since the transitions are `t`-independent
almost-isometries) makes the stage maps of overlapping members `C^∞`-close, so a centre of mass in
the stage regular part `R^i` (smooth near the images, `hcompat`) glues them for large `i`;
injectivity on a compact holds for large `i` because two limits of the same sequence within `C`
coincide (converges_iff), and openness of `V_i` because the glued map is a local diffeomorphism.
Letting the exhaustion index grow slowly with `n` (`U n = ∅` for small `n`) removes the need for a
further subsequence. Estimated 600–900 lines; split first (exhaustion, centre of mass,
injectivity). -/
def Thm921SubseqGlueStatement : Prop :=
  ∀ {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)}
    {A : Set ℝ} {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ}
    {H : ℝ≥0}, Setting P C J H →
    ∀ (hI : ∀ o, (P o).times.OrdConnected) (hIn : ∀ o, (P o).times.Nontrivial)
      (hcompat : RegularPartsCompatible P) (σ ns : ℕ → ℕ), StrictMono σ → StrictMono ns →
    ∀ (ι : Type), Countable ι →
    ∀ (K : ι → ConvergenceChart (fun o => P (o.map (σ ∘ ns)))
        (C.reindex (Option.map (σ ∘ ns))) J),
      Thm921OpenAtlas C J hI hIn hcompat σ ns K →
      ∃ (U : ℕ → Set (P none).flow.SpaceTime)
        (V : ∀ n : ℕ, Set (P (some (σ (ns n)))).flow.SpaceTime)
        (ψ : ∀ n : ℕ, ↥(U n) → (P (some (σ (ns n)))).flow.SpaceTime),
        Thm921Exhaustion C J hI hIn hcompat σ ns U V ψ ∧
          ∀ α, Thm921ClauseAAt σ ns ψ id (K α)

/-- **(A) Clause (a) in every chart along every further subsequence** (Bamler II Theorem 9.21(a),
arXiv v2 9.31(a), l.5436–5440; proof l.6100–6120). From the exhaustion and (a) for the atlas
members along `id`, (a) holds for every chart `K'` along `σ ∘ ns ∘ κ` whose image lies in
`R*_{<top}`.

Why true: `Ω'_k = (K'.toCarrier k)⁻¹ ∘ (K'.chart k)⁻¹ ∘ ψ_{κ k} ∘ K'.lim` is determined pointwise
(`toCarrier` eventually injective). Near a point of `K'.lim`'s image take an atlas member `K α`
(the cover); restricted along `κ`, its (a) is (a) along `id` reindexed by `κ`, and the transition
between `K'` and `K α` along `σ ∘ ns ∘ κ` tends to the limit transition in `C⁰` (both
`converges_iff`) hence in `C^∞` (both `metric_tendsto`; `t`-independent almost-isometries).
Composing gives `Ω'_k → pr₂` in `C^∞` on compacts of the interior chart times; the compacts lie in
some `U n` (open, monotone, exhausting). Estimated 300–450 lines. -/
def Thm921SubseqClauseAStatement : Prop :=
  ∀ {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)}
    {A : Set ℝ} {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ}
    {H : ℝ≥0}, Setting P C J H →
    ∀ (hI : ∀ o, (P o).times.OrdConnected) (hIn : ∀ o, (P o).times.Nontrivial)
      (hcompat : RegularPartsCompatible P) (σ ns : ℕ → ℕ), StrictMono σ → StrictMono ns →
    ∀ (ι : Type), Countable ι →
    ∀ (K : ι → ConvergenceChart (fun o => P (o.map (σ ∘ ns)))
        (C.reindex (Option.map (σ ∘ ns))) J),
      Thm921OpenAtlas C J hI hIn hcompat σ ns K →
    ∀ (U : ℕ → Set (P none).flow.SpaceTime)
      (V : ∀ n : ℕ, Set (P (some (σ (ns n)))).flow.SpaceTime)
      (ψ : ∀ n : ℕ, ↥(U n) → (P (some (σ (ns n)))).flow.SpaceTime),
      Thm921Exhaustion C J hI hIn hcompat σ ns U V ψ →
      (∀ α, Thm921ClauseAAt σ ns ψ id (K α)) →
      ∀ κ : ℕ → ℕ, StrictMono κ →
        ∀ K' : ConvergenceChart (fun o => P (o.map (σ ∘ ns ∘ κ)))
            (C.reindex (Option.map (σ ∘ ns ∘ κ))) J,
          range K'.lim.toSpaceTime ⊆
            smoothSet C J hI hIn hcompat ∩ {z | ∃ s ∈ I none, (z.time : ℝ) < s} →
          Thm921ClauseAAt σ ns ψ κ K'

/-- **(C) Clause (c) as an iff** (Bamler II Theorem 9.21(c), arXiv v2 9.31(c), l.5443–5445;
proof l.6120–6140): for `x ∈ R*_{<top}`, `x_i → x` within `C` along `σ ∘ ns` iff
`x_i = ψ_i(y_i)` eventually with `y_i → x`.

Why true: take an atlas member `K α` with `x = K α.lim (p, t)`; its chart times are open, so `t` is
interior. (⇐) `y_i → x` lies eventually in the open image of `K α.lim` (an open embedding), so
`y_i = K α.lim (p_i, t_i)` with `(p_i, t_i) → (p, t)`; by (a) `x_i = ψ_i(y_i)` is
`K α.chart i (toCarrier i (Ω_i (t_i, p_i)), t_i)` with `Ω_i (t_i, p_i) → p`, and `converges_iff`
(⇐, `κ = id`) gives convergence within `C`. (⇒) `converges_iff` (⇒) gives chart coordinates
`q_i → (p, t)` of `x_i`; `Ω_i(t, ·) → id` in `C¹` near `p` (smooth coordinate functions in (a)),
so by the quantitative inverse function theorem `q_i.1 = Ω_i (q_i.2, p_i)` with `p_i → p`, and
`y_i = K α.lim (p_i, q_i.2)` works. Estimated 200–300 lines. -/
def Thm921SubseqClauseCStatement : Prop :=
  ∀ {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)}
    {A : Set ℝ} {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ}
    {H : ℝ≥0}, Setting P C J H →
    ∀ (hI : ∀ o, (P o).times.OrdConnected) (hIn : ∀ o, (P o).times.Nontrivial)
      (hcompat : RegularPartsCompatible P) (σ ns : ℕ → ℕ), StrictMono σ → StrictMono ns →
    ∀ (ι : Type), Countable ι →
    ∀ (K : ι → ConvergenceChart (fun o => P (o.map (σ ∘ ns)))
        (C.reindex (Option.map (σ ∘ ns))) J),
      Thm921OpenAtlas C J hI hIn hcompat σ ns K →
    ∀ (U : ℕ → Set (P none).flow.SpaceTime)
      (V : ∀ n : ℕ, Set (P (some (σ (ns n)))).flow.SpaceTime)
      (ψ : ∀ n : ℕ, ↥(U n) → (P (some (σ (ns n)))).flow.SpaceTime),
      Thm921Exhaustion C J hI hIn hcompat σ ns U V ψ →
      (∀ α, Thm921ClauseAAt σ ns ψ id (K α)) →
      ∀ x : (P none).flow.SpaceTime,
        x ∈ smoothSet C J hI hIn hcompat ∩ {z | ∃ s ∈ I none, (z.time : ℝ) < s} →
        ∀ xs : ∀ n : ℕ, (P (some (σ (ns n)))).flow.SpaceTime,
          (C.reindex (Option.map (σ ∘ ns))).PointConvergesWithin
              (fun o => (extend (P := fun o => P (o.map (σ ∘ ns))) x xs o).time)
              (fun o => (extend (P := fun o => P (o.map (σ ∘ ns))) x xs o).point) J ↔
            ∃ y : ℕ → (P none).flow.SpaceTime,
              (∀ᶠ n in atTop, ∃ h : y n ∈ U n, ψ n ⟨y n, h⟩ = xs n) ∧
              Tendsto y atTop (𝓝 x)

/-- **(EF) Clauses (e) and (f) in every limit regular chart** (Bamler II Theorem 9.21(e), (f),
arXiv v2 9.31(e), (f), l.5448–5455; proof l.6140–6165; V-9 domains `t < t(x_∞)`, `t < T none`):
through `pullFun φ id` for an arbitrary regular chart `φ` of `X^∞`, `K^i(x_i; ψ_i(·)) → K^∞(x_∞; ·)`
and `w_i ∘ ψ_i → w_∞` in `C^∞_loc` on the part of `φ` over `R*_{<top}`.

Why true: `C^∞_loc` convergence is local. Near a point of the domain take an atlas member `K α`
whose image contains it (the cover; open chart times); the transition from `φ` to `K α.lim` is
smooth (`hcompat`) and time-preserving. On `K α` the stage functions read through
`K α.chart i ∘ toCarrier i` converge: (e) by `ConvergenceChart.heatKernel_tendsto` (from `hS`,
retained set `J`), (f) by the field `conjugate_tendsto` along `κ = id`. By (a),
`ψ_i ∘ K α.lim = K α.chart i ∘ (toCarrier i ∘ Ω_i, t)` with `Ω_i → pr₂` in `C^∞`, and the
composition of `C^∞_loc`-convergent sequences converges; on compacts of the domain the `dite` in
`U n` is eventually its first branch. Estimated 300–400 lines (a composition lemma for
`CInfLocConvergesOn`, the locality lemma for open covers, and the two clauses). -/
def Thm921SubseqClauseEFStatement : Prop :=
  ∀ {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)}
    {A : Set ℝ} {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ}
    {H : ℝ≥0}, Setting P C J H →
    ∀ (hI : ∀ o, (P o).times.OrdConnected) (hIn : ∀ o, (P o).times.Nontrivial)
      (hcompat : RegularPartsCompatible P) (σ ns : ℕ → ℕ), StrictMono σ → StrictMono ns →
    ∀ (ι : Type), Countable ι →
    ∀ (K : ι → ConvergenceChart (fun o => P (o.map (σ ∘ ns)))
        (C.reindex (Option.map (σ ∘ ns))) J),
      Thm921OpenAtlas C J hI hIn hcompat σ ns K →
    ∀ (U : ℕ → Set (P none).flow.SpaceTime)
      (V : ∀ n : ℕ, Set (P (some (σ (ns n)))).flow.SpaceTime)
      (ψ : ∀ n : ℕ, ↥(U n) → (P (some (σ (ns n)))).flow.SpaceTime),
      Thm921Exhaustion C J hI hIn hcompat σ ns U V ψ →
      (∀ α, Thm921ClauseAAt σ ns ψ id (K α)) →
      (∀ (x : (P none).flow.SpaceTime) (xs : ∀ n : ℕ, (P (some (σ (ns n)))).flow.SpaceTime),
        (C.reindex (Option.map (σ ∘ ns))).PointConvergesWithin
            (fun o => (extend (P := fun o => P (o.map (σ ∘ ns))) x xs o).time)
            (fun o => (extend (P := fun o => P (o.map (σ ∘ ns))) x xs o).point) J →
        ∀ φ : (P none).flow.RegularChart,
          CInfLocConvergesOn (n := φ.dim)
            {z | z.1 ∈ interior φ.times ∧ z.1 < (x.time : ℝ) ∧ ∃ h : z.1 ∈ φ.times,
              φ.toSpaceTime (z.2, ⟨z.1, h⟩) ∈
                smoothSet C J hI hIn hcompat ∩ {z | ∃ s ∈ I none, (z.time : ℝ) < s}}
            (fun n => pullFun φ id (fun y => open scoped Classical in
              if h : y ∈ U n then
                (P (some (σ (ns n)))).flow.regularPartHeatKernel (xs n) (ψ n ⟨y, h⟩)
              else 0))
            (pullFun φ id ((P none).flow.regularPartHeatKernel x))) ∧
      (∀ T : Option ℕ → ℝ, Tendsto (fun n => T (some n)) atTop (𝓝 (T none)) →
        ∀ (μ : ∀ o, ((P (o.map (σ ∘ ns))).flow.restrict
            (inter_subset_left : (P (o.map (σ ∘ ns))).times ∩ Iio (T o) ⊆
              (P (o.map (σ ∘ ns))).times)).ConjugateHeatFlow)
          (w : ∀ o, (P (o.map (σ ∘ ns))).flow.SpaceTime → ℝ) (J₀ : Set ℝ),
          (C.reindex (Option.map (σ ∘ ns))).ConjugateFlowConvergesWithinOnCompacts
            (fun o => (P (o.map (σ ∘ ns))).times ∩ Iio (T o)) (fun _ => inter_subset_left)
            μ J₀ →
          (∀ o, IsChartDensityBefore (P (o.map (σ ∘ ns))).flow (T o) (μ o) (w o)) →
          ∀ φ : (P none).flow.RegularChart,
            CInfLocConvergesOn (n := φ.dim)
              {z | z.1 ∈ interior φ.times ∧ z.1 < T none ∧ ∃ h : z.1 ∈ φ.times,
                φ.toSpaceTime (z.2, ⟨z.1, h⟩) ∈
                  smoothSet C J hI hIn hcompat ∩ {z | ∃ s ∈ I none, (z.time : ℝ) < s}}
              (fun n => pullFun φ id (fun y => open scoped Classical in
                if h : y ∈ U n then w (some n) (ψ n ⟨y, h⟩) else 0))
              (pullFun φ id (w none)))

/-! ## The closer -/

/-- **Theorem 9.21, sub-subsequence form, over its four children** (G), (A), (C), (EF): the open
atlas `thm921_atlas_of_setting_isOpen` (proved, hypothesis-free) is taken once along `σ ∘ ns`,
glued once by (G), and the glued `(U, V, ψ)` is passed as data to (A), (C), (EF). -/
theorem bamComp_thm_9_21_subseq_of_children (hG : Thm921SubseqGlueStatement.{u, v})
    (hA : Thm921SubseqClauseAStatement.{u, v}) (hC : Thm921SubseqClauseCStatement.{u, v})
    (hEF : Thm921SubseqClauseEFStatement.{u, v}) :
    bamComp_thm_9_21_subseq_Statement.{u, v} := by
  intro I P A C J H hS hI hIn hcompat σ hσ
  obtain ⟨ns, hns, ι, hι, K, hcov, hLF, htr, hhk, htw, hopen⟩ :=
    thm921_atlas_of_setting_isOpen hS hI hIn hcompat σ hσ
  have hK : Thm921OpenAtlas C J hI hIn hcompat σ ns K := ⟨hcov, hLF, htr, hhk, htw, hopen⟩
  obtain ⟨U, V, ψ, hE, hAid⟩ := hG hS hI hIn hcompat σ ns hσ hns ι hι K hK
  have hEF' := hEF hS hI hIn hcompat σ ns hσ hns ι hι K hK U V ψ hE hAid
  obtain ⟨hmono, hU, hUo, hV, hψ, ht⟩ := hE
  exact ⟨ns, hns, U, V, ψ, hmono, hU, hUo, hV, hψ, ht,
    fun κ hκ K' hK' => hA hS hI hIn hcompat σ ns hσ hns ι hι K hK U V ψ
      ⟨hmono, hU, hUo, hV, hψ, ht⟩ hAid κ hκ K' hK',
    hC hS hI hIn hcompat σ ns hσ hns ι hι K hK U V ψ ⟨hmono, hU, hUo, hV, hψ, ht⟩ hAid,
    hEF'.1, hEF'.2⟩

end Bamler.MetricFlow.SmoothConvergence
