/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ConvergenceChartAtlasDiagonal
import RicciFlow.Bamler.MetricFlow.ConvergenceChartAtlasCover
import RicciFlow.Bamler.MetricFlow.ConvergenceChartTransition
import RicciFlow.Bamler.MetricFlow.ConvergenceChartTimewise

/-!
# Theorem 9.21 in atlas form (atlas lane A2, A2-D)

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Section 9.4,
Theorem 9.21 (`Thm_smooth_convergence`, arXiv v2 `synthflow31-arxiv-2.tex` l.5430–5455; its proof
l.6018–6186), in the owner's atlas form (F0's `ConvergenceChart`). Checkpoint A2-D of atlas lane
A2 (Theorem 9.21 in atlas form, scout S-L9's `thm921_atlas`; plan on the related development, comment project review;
the lead's decisions, review notes).

Along a further subsequence `σ ∘ ns` of every subsequence `σ` there is a countable family of atlas
members (F0's `ConvergenceChart`, along `σ ∘ ns`) whose limit charts cover exactly
`R*_{<top} = R* ∩ X^∞_{<sup I^∞}`, with `R*` the set of the original sequence, and whose images
are locally finite in `R*_{<top}` (the cover of l.6036); every pair of members has the
transitions of Claim 9.21.1 (l.6021–6033) and Theorem 9.21(b), and every member has
Theorem 9.21(d) (l.6165–6185).

## Main results

- `thm921_atlas_of_domain` (the core): the statement from F0's uniform chart clause `huni` below
  the top and the domain clause below the top (the conclusion of the lead's
  `domain_below_of_export`, written out). Claim 9.21.1 is `ConvergenceChart.transitions_tendsto`,
  (d) is `ConvergenceChart.timewise_tendsto`, and (b) is
  `ConvergenceChart.heatKernelPairTendsto_of_isOpen`, the members having open chart times.
- `thm921_atlas_of_domain_all`: the same statement, with (b) from IC-119's
  `ConvergenceChart.heatKernelPairTendsto_all`, which does not use the open chart times.
- `thm921_atlas`: scout S-L9's frozen statement (probe l.418–434, verbatim up to one line break),
  with the global domain clause `Lemma923DomainCorrected`; a corollary of the core.
- `thm921_atlas_of_setting` (the headline): the statement from `Setting`, `hI`, `hIn` and
  `hcompat` alone. Both inputs of the core come from Air's export of Lemma 9.23,
  `lemma923_chart_uniform_bounded`, through the lead's `uniformChartAt_of_export` and
  `domain_below_of_export`.
- `thm921_atlas_of_setting_isOpen`: the headline's conclusion, with the members' chart times
  open in addition.

## Proof repairs (route, not statement)

The route is A2-A (`ConvergenceChartAtlasDiagonal`) and A2-BC (`ConvergenceChartAtlasCover`);
their module docstrings record the repairs. In brief:
- each chart exists only along a further subsequence (Lemma 9.23, l.5483–5502), so a countable
  cover of `R*_{<top}` is chosen before the subsequence, by the second countability of `R^∞`
  (`exists_countable_uniformCover`), and one diagonal subsequence carries all its members
  (`ConvergenceChart.exists_diagonal`);
- l.6036's "after possibly shrinking": a countable subcover is not locally finite, so the atlas
  consists of restrictions of the members to chart boxes, from Mathlib's paracompactness
  refinement on `R*_{<top}` (`exists_locallyFinite_restrict`), with interior chart times below
  the top from IC-119's `ConvergenceChart.mem_interior_times`;
- an empty `R*_{<top}` has the empty atlas (`ι = Empty`).

## Labels

- `thm921_atlas_of_setting` (headline): **C given `Setting`** (`hI`, `hIn`, `hcompat` are the
  well-formedness parameters of `smoothSet`, obtained from `Setting` by
  `Setting.ordConnected_times`, by `Setting.nontrivial_times` for nonempty time sets, and by
  `Setting.regularPartsCompatible'`); `thm921_atlas` (frozen corollary):
  **C given `Setting`**, its `huni` and `hdom` being redundant. Both on statement-level grounds
  only:
  - the atlas form `∀ σ ∃ ns`: a countable family of chart members along a further subsequence of
    every subsequence, locally finite in `R*_{<top}`, each with its own stage charts, in place of
    one exhaustion `U_1 ⊂ U_2 ⊂ …` of `R*` with global maps `ψ_i` (owner's decision of
    2026-11-01);
  - the domain `R*` below the top, `R* ∩ X^∞_{<sup I^∞}` (V-9); `R*` at `t_max` is outside the
    statement;
  - Theorem 9.21(b) in F0's pointwise form `HeatKernelPairTendsto`, with V-9's sign `t < s`.

  For `thm921_atlas_of_setting`, the corrected domain of `φ_∞` enters only through the export of
  Lemma 9.23; that is a route, not a ground.
- `thm921_atlas_of_domain`, `thm921_atlas_of_domain_all` (the core and its variant): **C given
  `Setting`, `huni` and the domain clause below the top**, on the same statement-level grounds.
- `thm921_atlas_of_setting_isOpen`: **P** (an additive lemma: the headline's atlas can be chosen
  with open chart times).

No condition (K), no named `Prop` packaging a conclusion and no definition is introduced. `huni`
and the domain clause are pointwise inputs (Lemma 9.23's chart clause and domain clause at each
point of `R*_{<top}`), not the atlas.
-/

open Set

open scoped NNReal

universe u v

namespace Bamler.MetricFlow.SmoothConvergence

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ}

/-- **The members of the atlas along one subsequence, with open chart times**: along a further
subsequence `σ ∘ ns` of `σ`, a countable family of members whose images cover exactly
`R*_{<top}` and are locally finite in it, with open chart times. A2-B's countable cover, A2-A's
diagonal subsequence and A2-C's refinement; the empty atlas if `R*_{<top}` is empty. -/
private theorem exists_atlas_isOpen {H : ℝ≥0} (hS : Setting P C J H)
    {hI : ∀ o, (P o).times.OrdConnected} {hIn : ∀ o, (P o).times.Nontrivial}
    {hcompat : RegularPartsCompatible P}
    (huni : ∀ x ∈ smoothSet C J hI hIn hcompat, (∃ s ∈ I none, (x.time : ℝ) < s) →
      UniformChartAt P C J x)
    (hdomb : ∀ x ∈ smoothSet C J hI hIn hcompat, (∃ s ∈ I none, (x.time : ℝ) < s) →
      x ∈ (P none).flow.regularPart ∧
        ∃ U : Set (P none).flow.SpaceTime, IsOpen U ∧ x ∈ U ∧
          U ⊆ (P none).flow.regularPart ∧ U ⊆ smoothSet C J hI hIn hcompat ∧
          ∀ z ∈ U, ∃ s ∈ I none, (z.time : ℝ) < s)
    {σ : ℕ → ℕ} (hσ : StrictMono σ) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧
      ∃ (ι : Type) (_ : Countable ι)
        (K : ι → ConvergenceChart (fun o => P (o.map (σ ∘ ns)))
          (C.reindex (Option.map (σ ∘ ns))) J),
        (⋃ α, range (K α).lim.toSpaceTime) =
          smoothSet C J hI hIn hcompat ∩ {z | ∃ s ∈ I none, (z.time : ℝ) < s} ∧
        LocallyFinite (fun α => (Subtype.val :
          ↥(smoothSet C J hI hIn hcompat ∩ {z | ∃ s ∈ I none, (z.time : ℝ) < s}) → _) ⁻¹'
            range (K α).lim.toSpaceTime) ∧
        ∀ α, IsOpen (K α).lim.times := by
  set X : Set (P none).flow.SpaceTime :=
    smoothSet C J hI hIn hcompat ∩ {z | ∃ s ∈ I none, (z.time : ℝ) < s}
  have hXR : X ⊆ (P none).flow.regularPart := fun x hx => (hdomb x hx.1 hx.2).1
  obtain ⟨O, T, hTc, hOo, hOX, hXT, hOK⟩ := exists_countable_uniformCover huni hdomb
  rcases T.eq_empty_or_nonempty with hT0 | hTne
  · have hX : X = ∅ := eq_empty_of_forall_notMem fun z hz => by
      obtain ⟨x, hxT, -⟩ := mem_iUnion₂.1 (hXT hz)
      rw [hT0] at hxT
      exact hxT
    exact ⟨id, strictMono_id, Empty, inferInstance, Empty.elim, by rw [hX, iUnion_of_empty],
      locallyFinite_of_finite _, fun α => α.elim⟩
  obtain ⟨x, rfl⟩ := hTc.exists_eq_range hTne
  obtain ⟨d, hd, hK⟩ := ConvergenceChart.exists_diagonal hσ (fun k => O (x k))
    fun k σ' hσ' => hOK (x k) σ' hσ'
  choose K hKO using hK
  obtain ⟨ι, hι, K', hU, hLF, hopen⟩ := exists_locallyFinite_restrict
    (hS.comp_strictMono (hσ.comp hd)) (hI none) (hIn none) X hXR (fun z hz => hz.2)
    (fun k => O (x k)) (fun k => hOo (x k)) (fun k => hOX (x k))
    (fun z hz => by
      obtain ⟨y, ⟨k, rfl⟩, hzy⟩ := mem_iUnion₂.1 (hXT hz)
      exact mem_iUnion.2 ⟨k, hzy⟩) K hKO
  exact ⟨d, hd, ι, hι, K', hU, hLF, hopen⟩

/-- **Theorem 9.21 in atlas form, core** (A2-D): the frozen `thm921_atlas` with its global domain
clause `hdom` (`Lemma923DomainCorrected`, every setting, including `t_max`) replaced by the domain
clause below the top for this setting, `hdomb` (the conclusion of the lead's
`domain_below_of_export`, written out): along a further subsequence `σ ∘ ns` of every
subsequence `σ`, a countable atlas of `R*_{<top}` (with `R*` of the original sequence), locally
finite in `R*_{<top}`, with Claim 9.21.1 and Theorem 9.21(b) for every pair of members and
Theorem 9.21(d) for every member. -/
theorem thm921_atlas_of_domain {H : ℝ≥0} (hS : Setting P C J H)
    (hI : ∀ o, (P o).times.OrdConnected)
    (hIn : ∀ o, (P o).times.Nontrivial) (hcompat : RegularPartsCompatible P)
    (huni : ∀ x ∈ smoothSet C J hI hIn hcompat, (∃ s ∈ I none, (x.time : ℝ) < s) →
      UniformChartAt P C J x)
    (hdomb : ∀ x ∈ smoothSet C J hI hIn hcompat, (∃ s ∈ I none, (x.time : ℝ) < s) →
      x ∈ (P none).flow.regularPart ∧
        ∃ U : Set (P none).flow.SpaceTime, IsOpen U ∧ x ∈ U ∧
          U ⊆ (P none).flow.regularPart ∧ U ⊆ smoothSet C J hI hIn hcompat ∧
          ∀ z ∈ U, ∃ s ∈ I none, (z.time : ℝ) < s) :
    ∀ σ : ℕ → ℕ, StrictMono σ → ∃ ns : ℕ → ℕ, StrictMono ns ∧
      ∃ (ι : Type) (_ : Countable ι)
        (K : ι → ConvergenceChart (fun o => P (o.map (σ ∘ ns)))
          (C.reindex (Option.map (σ ∘ ns))) J),
        (⋃ α, range (K α).lim.toSpaceTime) =
          smoothSet C J hI hIn hcompat ∩ {z | ∃ s ∈ I none, (z.time : ℝ) < s} ∧
        LocallyFinite (fun α => (Subtype.val :
          ↥(smoothSet C J hI hIn hcompat ∩ {z | ∃ s ∈ I none, (z.time : ℝ) < s}) → _) ⁻¹'
            range (K α).lim.toSpaceTime) ∧
        (∀ α β, TransitionsTendstoId (K α) (K β)) ∧
        (∀ α β, HeatKernelPairTendsto (K α) (K β)) ∧
        (∀ α, TimewiseTendsto (K α)) := by
  intro σ hσ
  obtain ⟨ns, hns, ι, hι, K, hU, hLF, hopen⟩ := exists_atlas_isOpen hS huni hdomb hσ
  have hSn := hS.comp_strictMono (hσ.comp hns)
  exact ⟨ns, hns, ι, hι, K, hU, hLF, fun α β => (K α).transitions_tendsto (K β),
    fun α β => (K α).heatKernelPairTendsto_of_isOpen hSn (K β) (hopen β),
    fun α => (K α).timewise_tendsto hSn⟩

/-- **Theorem 9.21 in atlas form, core, variant** (A2-D): the statement of
`thm921_atlas_of_domain`, with Theorem 9.21(b) for every pair of members from IC-119's
`ConvergenceChart.heatKernelPairTendsto_all` instead of the open chart times of the members. -/
theorem thm921_atlas_of_domain_all {H : ℝ≥0} (hS : Setting P C J H)
    (hI : ∀ o, (P o).times.OrdConnected)
    (hIn : ∀ o, (P o).times.Nontrivial) (hcompat : RegularPartsCompatible P)
    (huni : ∀ x ∈ smoothSet C J hI hIn hcompat, (∃ s ∈ I none, (x.time : ℝ) < s) →
      UniformChartAt P C J x)
    (hdomb : ∀ x ∈ smoothSet C J hI hIn hcompat, (∃ s ∈ I none, (x.time : ℝ) < s) →
      x ∈ (P none).flow.regularPart ∧
        ∃ U : Set (P none).flow.SpaceTime, IsOpen U ∧ x ∈ U ∧
          U ⊆ (P none).flow.regularPart ∧ U ⊆ smoothSet C J hI hIn hcompat ∧
          ∀ z ∈ U, ∃ s ∈ I none, (z.time : ℝ) < s) :
    ∀ σ : ℕ → ℕ, StrictMono σ → ∃ ns : ℕ → ℕ, StrictMono ns ∧
      ∃ (ι : Type) (_ : Countable ι)
        (K : ι → ConvergenceChart (fun o => P (o.map (σ ∘ ns)))
          (C.reindex (Option.map (σ ∘ ns))) J),
        (⋃ α, range (K α).lim.toSpaceTime) =
          smoothSet C J hI hIn hcompat ∩ {z | ∃ s ∈ I none, (z.time : ℝ) < s} ∧
        LocallyFinite (fun α => (Subtype.val :
          ↥(smoothSet C J hI hIn hcompat ∩ {z | ∃ s ∈ I none, (z.time : ℝ) < s}) → _) ⁻¹'
            range (K α).lim.toSpaceTime) ∧
        (∀ α β, TransitionsTendstoId (K α) (K β)) ∧
        (∀ α β, HeatKernelPairTendsto (K α) (K β)) ∧
        (∀ α, TimewiseTendsto (K α)) := by
  intro σ hσ
  obtain ⟨ns, hns, ι, hι, K, hU, hLF, -⟩ := exists_atlas_isOpen hS huni hdomb hσ
  have hSn := hS.comp_strictMono (hσ.comp hns)
  exact ⟨ns, hns, ι, hι, K, hU, hLF, fun α β => (K α).transitions_tendsto (K β),
    fun α β => (K α).heatKernelPairTendsto_all hSn (K β),
    fun α => (K α).timewise_tendsto hSn⟩

/-- **A2, Theorem 9.21 in atlas form below `sup I^∞`, subsequential** (scout S-L9's frozen
statement, probe l.418–434, verbatim up to one line break): along a further subsequence of every
subsequence there is a countable locally finite atlas of `R* ∩ X^∞_{< sup}` (with `R*` of the
ORIGINAL sequence). Inputs: L7's uniform chart clause and the full-sequence domain clause. A
corollary of `thm921_atlas_of_domain`: `hdom` is used only at this setting and below the top. -/
theorem thm921_atlas {H : ℝ≥0} (hS : Setting P C J H) (hI : ∀ o, (P o).times.OrdConnected)
    (hIn : ∀ o, (P o).times.Nontrivial) (hcompat : RegularPartsCompatible P)
    (huni : ∀ x ∈ smoothSet C J hI hIn hcompat, (∃ s ∈ I none, (x.time : ℝ) < s) →
      UniformChartAt P C J x)
    (hdom : Lemma923DomainCorrected.{u, v}) :
    ∀ σ : ℕ → ℕ, StrictMono σ → ∃ ns : ℕ → ℕ, StrictMono ns ∧
      ∃ (ι : Type) (_ : Countable ι)
        (K : ι → ConvergenceChart (fun o => P (o.map (σ ∘ ns)))
          (C.reindex (Option.map (σ ∘ ns))) J),
        (⋃ α, range (K α).lim.toSpaceTime) =
          smoothSet C J hI hIn hcompat ∩ {z | ∃ s ∈ I none, (z.time : ℝ) < s} ∧
        LocallyFinite (fun α => (Subtype.val :
          ↥(smoothSet C J hI hIn hcompat ∩ {z | ∃ s ∈ I none, (z.time : ℝ) < s}) → _) ⁻¹'
            range (K α).lim.toSpaceTime) ∧
        (∀ α β, TransitionsTendstoId (K α) (K β)) ∧
        (∀ α β, HeatKernelPairTendsto (K α) (K β)) ∧
        (∀ α, TimewiseTendsto (K α)) :=
  thm921_atlas_of_domain hS hI hIn hcompat huni fun x hx hlt => by
    obtain ⟨hR, U, hUo, hxU, hUR, hUs, hUb⟩ := hdom I P A C J H hS hI hIn hcompat x hx
    exact ⟨hR, U, hUo, hxU, hUR, hUs, hUb hlt⟩

/-- **Theorem 9.21 in atlas form from `Setting` alone** (A2-D headline): along a further
subsequence `σ ∘ ns` of every subsequence `σ`, a countable atlas of `R*_{<top}` (with `R*` of the
original sequence), locally finite in `R*_{<top}`, with Claim 9.21.1 and Theorem 9.21(b) for
every pair of members and Theorem 9.21(d) for every member. The core `thm921_atlas_of_domain`,
with `huni` from `uniformChartAt_of_export` and the domain clause from `domain_below_of_export`,
both fed with Air's export `lemma923_chart_uniform_bounded`. -/
theorem thm921_atlas_of_setting {H : ℝ≥0} (hS : Setting P C J H)
    (hI : ∀ o, (P o).times.OrdConnected) (hIn : ∀ o, (P o).times.Nontrivial)
    (hcompat : RegularPartsCompatible P) :
    ∀ σ : ℕ → ℕ, StrictMono σ → ∃ ns : ℕ → ℕ, StrictMono ns ∧
      ∃ (ι : Type) (_ : Countable ι)
        (K : ι → ConvergenceChart (fun o => P (o.map (σ ∘ ns)))
          (C.reindex (Option.map (σ ∘ ns))) J),
        (⋃ α, range (K α).lim.toSpaceTime) =
          smoothSet C J hI hIn hcompat ∩ {z | ∃ s ∈ I none, (z.time : ℝ) < s} ∧
        LocallyFinite (fun α => (Subtype.val :
          ↥(smoothSet C J hI hIn hcompat ∩ {z | ∃ s ∈ I none, (z.time : ℝ) < s}) → _) ⁻¹'
            range (K α).lim.toSpaceTime) ∧
        (∀ α β, TransitionsTendstoId (K α) (K β)) ∧
        (∀ α β, HeatKernelPairTendsto (K α) (K β)) ∧
        (∀ α, TimewiseTendsto (K α)) :=
  thm921_atlas_of_domain hS hI hIn hcompat
    (uniformChartAt_of_export hI hIn hcompat (lemma923_chart_uniform_bounded hS hI hIn hcompat))
    fun x hx hlt => domain_below_of_export hS hI hIn hcompat
      (lemma923_chart_uniform_bounded hS hI hIn hcompat) x hx hlt

/-- **The atlas of the headline with open chart times** (additive): the conclusion of
`thm921_atlas_of_setting`, with the chart times `(K α).lim.times` of all members open in
addition (the members are restrictions of chart members to chart boxes `V × (t - ε, t + ε)`).
Cited for Theorem 9.21, it carries the headline's atlas-form qualifications. -/
theorem thm921_atlas_of_setting_isOpen {H : ℝ≥0} (hS : Setting P C J H)
    (hI : ∀ o, (P o).times.OrdConnected) (hIn : ∀ o, (P o).times.Nontrivial)
    (hcompat : RegularPartsCompatible P) :
    ∀ σ : ℕ → ℕ, StrictMono σ → ∃ ns : ℕ → ℕ, StrictMono ns ∧
      ∃ (ι : Type) (_ : Countable ι)
        (K : ι → ConvergenceChart (fun o => P (o.map (σ ∘ ns)))
          (C.reindex (Option.map (σ ∘ ns))) J),
        (⋃ α, range (K α).lim.toSpaceTime) =
          smoothSet C J hI hIn hcompat ∩ {z | ∃ s ∈ I none, (z.time : ℝ) < s} ∧
        LocallyFinite (fun α => (Subtype.val :
          ↥(smoothSet C J hI hIn hcompat ∩ {z | ∃ s ∈ I none, (z.time : ℝ) < s}) → _) ⁻¹'
            range (K α).lim.toSpaceTime) ∧
        (∀ α β, TransitionsTendstoId (K α) (K β)) ∧
        (∀ α β, HeatKernelPairTendsto (K α) (K β)) ∧
        (∀ α, TimewiseTendsto (K α)) ∧
        ∀ α, IsOpen (K α).lim.times := by
  intro σ hσ
  have hexp := lemma923_chart_uniform_bounded hS hI hIn hcompat
  obtain ⟨ns, hns, ι, hι, K, hU, hLF, hopen⟩ := exists_atlas_isOpen hS
    (uniformChartAt_of_export hI hIn hcompat hexp)
    (fun x hx hlt => domain_below_of_export hS hI hIn hcompat hexp x hx hlt) hσ
  have hSn := hS.comp_strictMono (hσ.comp hns)
  exact ⟨ns, hns, ι, hι, K, hU, hLF, fun α β => (K α).transitions_tendsto (K β),
    fun α β => (K α).heatKernelPairTendsto_of_isOpen hSn (K β) (hopen β),
    fun α => (K α).timewise_tendsto hSn, hopen⟩

end Bamler.MetricFlow.SmoothConvergence
