/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ConvergenceChartRestrict
import RicciFlow.Bamler.MetricFlow.ConvergenceChartKernelPairAll
import RicciFlow.Bamler.MetricFlow.RegularPartSecondCountable
import Mathlib.Topology.Compactness.Paracompact

/-!
# Theorem 9.21 in atlas form: the countable cover and the locally finite refinement (A2-BC)

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Section 9.4,
Theorem 9.21 (`Thm_smooth_convergence`, arXiv v2 `synthflow31-arxiv-2.tex` l.5430–5455; its proof
l.6018–6186), in the owner's atlas form (F0's `ConvergenceChart`). Checkpoints A2-B and A2-C of
atlas lane A2 (Theorem 9.21 in atlas form, scout S-L9's `thm921_atlas`; plan on the related development, comment
project review).

The proof picks a chart `ψ^x` at every `x ∈ R*` (l.6019) and then, "after possibly shrinking",
a sequence of points `x_j ∈ R*` whose domains `U'_j` form a locally finite cover of `R*` by
relatively compact subsets (l.6036). Here `R*` is replaced by its part `R*_{<top}` below
`sup I^∞` (V-9), the domain of the frozen `thm921_atlas`.

## Main results

- `exists_countable_uniformCover` (A2-B): open sets `O x ⊆ R*_{<top}`, one at each point `x`,
  each lying in the image of a member along a further subsequence of every subsequence, with a
  countable subfamily covering `R*_{<top}`. The cover is chosen before the subsequence:
  `O x = int W_x ∩ U_x`, with `W_x` from F0's `UniformChartAt` and `U_x` from the domain clause
  below the top (the conclusion of the lead's `domain_below_of_export`).
- `exists_locallyFinite_restrict_of_interior` (A2-C): along one subsequence, given a countable
  open cover of a set `X ⊆ R^∞` by sets lying in the images of members `K k`, and interior chart
  times at the points of `X`, a countable family of restricted members (F0/lead's
  `ConvergenceChart.restrict` to chart boxes `V × (t - ε, t + ε)`) with open chart times whose
  images cover exactly `X` and are locally finite in the subspace `X`.
- `exists_locallyFinite_restrict` (A2-C): the same below the top under `Setting`, the interior
  chart times coming from IC-119's `ConvergenceChart.mem_interior_times`.
- `atlas_of_eq_empty`: the empty atlas (`ι = Empty`) of an empty domain, with the frozen
  conclusion's clauses (b), (d) and the transitions vacuous.

## Proof repairs (route, not statement)

- Each chart exists only along a further subsequence (Lemma 9.23, l.5483–5502), so the cover is
  chosen before the subsequence and made countable first, by the second countability of `R^∞`
  (`secondCountableTopology_regularPart_of_ordConnected`), since `R*_{<top} ⊆ R^∞`. The diagonal
  subsequence carrying the countably many members is A2-A (`ConvergenceChartAtlasDiagonal`).
- l.6036 "after possibly shrinking": a countable subcover alone is not locally finite. The
  locally finite family consists of restrictions of the members to chart boxes, obtained from
  Mathlib's `refinement_of_locallyCompact_sigmaCompact_of_nhds_basis` on the subspace `X`, with
  neighbourhood bases of images of open chart boxes (`IsOpenEmbedding.map_nhds_eq`); its index
  set is countable by `LocallyFinite.countable_univ` and is moved to `Type` by `Shrink`.
- `X` is Hausdorff through `R^∞` (`Bamler.MetricFlow.t2Space_regularPart`); the natural
  topology of space-time is only R1. `X` is weakly locally compact by compact chart boxes
  `K × [t - ε/2, t + ε/2]`, which need `t` interior to the chart times: F0's `RegularChart`
  allows a closed time end, excluded below the top by IC-119's `mem_interior_times`.
- Relative compactness of the images (l.6036) is not in the frozen conclusion and is not
  exported.

## Labels

All results are **P**. No condition (K), no named `Prop` packaging a conclusion and no
definition is introduced; the domain `R* ∩ X^∞_{<sup I^∞}` and the domain clause are spelled
out as in the frozen statement.
-/

open Set Filter Topology
open scoped Manifold NNReal

universe u v

namespace Bamler.MetricFlow.SmoothConvergence

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ}

/-- **A countable cover of `R*` below the top, chosen before the subsequence** (A2-B): open sets
`O x ⊆ R*_{<top}` (one at each point `x` of `R*_{<top}`), each lying in the image of a member
along a further subsequence of every subsequence, and a countable subfamily covering `R*_{<top}`.
Inputs: F0's `UniformChartAt` below the top and the domain clause below the top.
`O x = int W_x ∩ U_x`; countability from the second countability of `R^∞`
(`secondCountableTopology_regularPart_of_ordConnected`), since `R*_{<top} ⊆ R^∞`. -/
theorem exists_countable_uniformCover {hI : ∀ o, (P o).times.OrdConnected}
    {hIn : ∀ o, (P o).times.Nontrivial} {hcompat : RegularPartsCompatible P}
    (huni : ∀ x ∈ smoothSet C J hI hIn hcompat, (∃ s ∈ I none, (x.time : ℝ) < s) →
      UniformChartAt P C J x)
    (hdomb : ∀ x ∈ smoothSet C J hI hIn hcompat, (∃ s ∈ I none, (x.time : ℝ) < s) →
      x ∈ (P none).flow.regularPart ∧
        ∃ U : Set (P none).flow.SpaceTime, IsOpen U ∧ x ∈ U ∧
          U ⊆ (P none).flow.regularPart ∧ U ⊆ smoothSet C J hI hIn hcompat ∧
          ∀ z ∈ U, ∃ s ∈ I none, (z.time : ℝ) < s) :
    ∃ (O : ↥(smoothSet C J hI hIn hcompat ∩ {z | ∃ s ∈ I none, (z.time : ℝ) < s}) →
        Set (P none).flow.SpaceTime)
      (T : Set ↥(smoothSet C J hI hIn hcompat ∩ {z | ∃ s ∈ I none, (z.time : ℝ) < s})),
      T.Countable ∧ (∀ x, IsOpen (O x)) ∧
      (∀ x, O x ⊆ smoothSet C J hI hIn hcompat ∩ {z | ∃ s ∈ I none, (z.time : ℝ) < s}) ∧
      smoothSet C J hI hIn hcompat ∩ {z | ∃ s ∈ I none, (z.time : ℝ) < s} ⊆ ⋃ x ∈ T, O x ∧
      ∀ x (σ' : ℕ → ℕ), StrictMono σ' → ∃ ns : ℕ → ℕ, StrictMono ns ∧
        ∃ K : ConvergenceChart (fun o => P (o.map (σ' ∘ ns))) (C.reindex (Option.map (σ' ∘ ns)))
          J, O x ⊆ range K.lim.toSpaceTime := by
  set X : Set (P none).flow.SpaceTime :=
    smoothSet C J hI hIn hcompat ∩ {z | ∃ s ∈ I none, (z.time : ℝ) < s}
  have hXR : X ⊆ (P none).flow.regularPart := fun x hx => (hdomb x hx.1 hx.2).1
  have key : ∀ x : X, ∃ O : Set (P none).flow.SpaceTime,
      IsOpen O ∧ (x : (P none).flow.SpaceTime) ∈ O ∧ O ⊆ X ∧
      ∀ σ' : ℕ → ℕ, StrictMono σ' → ∃ ns : ℕ → ℕ, StrictMono ns ∧
        ∃ K : ConvergenceChart (fun o => P (o.map (σ' ∘ ns))) (C.reindex (Option.map (σ' ∘ ns)))
          J, O ⊆ range K.lim.toSpaceTime := by
    rintro ⟨x, hxs, hxb⟩
    obtain ⟨W, hW, hWK⟩ := huni x hxs hxb
    obtain ⟨-, U, hUo, hxU, -, hUs, hUb⟩ := hdomb x hxs hxb
    refine ⟨interior W ∩ U, isOpen_interior.inter hUo, ⟨mem_interior_iff_mem_nhds.2 hW, hxU⟩,
      fun z hz => ⟨hUs hz.2, hUb z hz.2⟩, fun σ' hσ' => ?_⟩
    obtain ⟨ns, hns, K, hWK', -⟩ := hWK σ' hσ'
    exact ⟨ns, hns, K, fun z hz => hWK' (interior_subset hz.1)⟩
  choose O hOo hxO hOX hOK using key
  have : SecondCountableTopology (P none).flow.regularPart :=
    secondCountableTopology_regularPart_of_ordConnected (hI none) (hIn none)
  have : SecondCountableTopology X := (Topology.IsEmbedding.inclusion hXR).secondCountableTopology
  obtain ⟨T, hTc, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun x : X => (Subtype.val : X → _) ⁻¹' O x) fun x => (hOo x).preimage continuous_subtype_val
  refine ⟨O, T, hTc, hOo, hOX, fun z hz => ?_, hOK⟩
  have hz' : (⟨z, hz⟩ : X) ∈ ⋃ x : X, (Subtype.val : X → _) ⁻¹' O x :=
    mem_iUnion.2 ⟨⟨z, hz⟩, hxO _⟩
  rw [← hTU] at hz'
  obtain ⟨x, hxT, hzx⟩ := mem_iUnion₂.1 hz'
  exact mem_iUnion₂.2 ⟨x, hxT, hzx⟩

/-- **The locally finite refinement by restricted members, given interior chart times** (A2-C).
Given a countable open cover `O k` of a set `X ⊆ R^∞` by sets lying in the images of members
`K k` along one subsequence `f`, and given that the points of `X` sit at interior chart times of
the `K k` (`hint`), there is a countable family of members along `f` (restrictions of the `K k`
to chart boxes `V × (t - ε, t + ε)` by `ConvergenceChart.restrict`) with open chart times, whose
images cover exactly `X` and are locally finite in the subspace `X`. Proof: `X` is Hausdorff and
second countable (inside `R^∞`) and weakly locally compact (compact chart boxes), hence
σ-compact; the images of open chart boxes inside `O k` form neighbourhood bases
(`IsOpenEmbedding.map_nhds_eq`); Mathlib's
`refinement_of_locallyCompact_sigmaCompact_of_nhds_basis` and `LocallyFinite.countable_univ`. -/
theorem exists_locallyFinite_restrict_of_interior {f : ℕ → ℕ}
    (hI : (P none).times.OrdConnected) (hIn : (P none).times.Nontrivial)
    (X : Set (P none).flow.SpaceTime) (hXR : X ⊆ (P none).flow.regularPart)
    (O : ℕ → Set (P none).flow.SpaceTime) (hOo : ∀ k, IsOpen (O k)) (hOX : ∀ k, O k ⊆ X)
    (hXO : X ⊆ ⋃ k, O k)
    (K : ℕ → ConvergenceChart (fun o => P (o.map f)) (C.reindex (Option.map f)) J)
    (hKO : ∀ k, O k ⊆ range (K k).lim.toSpaceTime)
    (hint : ∀ k (q : (K k).lim.Carrier × (K k).lim.times),
      ((K k).lim.toSpaceTime q : (P none).flow.SpaceTime) ∈ X →
        (q.2 : ℝ) ∈ interior (K k).lim.times) :
    ∃ (ι : Type) (_ : Countable ι)
      (K' : ι → ConvergenceChart (fun o => P (o.map f)) (C.reindex (Option.map f)) J),
      (⋃ α, range (K' α).lim.toSpaceTime) = X ∧
      LocallyFinite (fun α => (Subtype.val : X → _) ⁻¹' range (K' α).lim.toSpaceTime) ∧
      ∀ α, IsOpen (K' α).lim.times := by
  classical
  have : T2Space X := (Topology.IsEmbedding.inclusion hXR).t2Space
  have : SecondCountableTopology (P none).flow.regularPart :=
    secondCountableTopology_regularPart_of_ordConnected hI hIn
  have : SecondCountableTopology X := (Topology.IsEmbedding.inclusion hXR).secondCountableTopology
  have hcoord : ∀ y : X, ∃ k, ∃ q : (K k).lim.Carrier × (K k).lim.times,
      (y : (P none).flow.SpaceTime) ∈ O k ∧
        ((K k).lim.toSpaceTime q : (P none).flow.SpaceTime) = (y : (P none).flow.SpaceTime) := by
    rintro ⟨y, hy⟩
    obtain ⟨k, hk⟩ := mem_iUnion.1 (hXO hy)
    obtain ⟨q, hq⟩ := hKO k hk
    exact ⟨k, q, hk, hq⟩
  choose kk q hqO hq using hcoord
  have hqi : ∀ y, ((q y).2 : ℝ) ∈ interior (K (kk y)).lim.times := fun y =>
    hint _ _ (by rw [hq y]; exact y.2)
  -- the neighbourhood bases: images of open chart boxes inside `O k`
  let pp : ∀ y : X, Set (K (kk y)).lim.Carrier × ℝ → Prop := fun y i =>
    (((q y).1 ∈ i.1 ∧ IsOpen i.1) ∧ (0 < i.2 ∧
      Ioo (((q y).2 : ℝ) - i.2) ((q y).2 + i.2) ⊆ (K (kk y)).lim.times)) ∧
    (K (kk y)).lim.toSpaceTime ''
      (i.1 ×ˢ (Subtype.val ⁻¹' Ioo (((q y).2 : ℝ) - i.2) ((q y).2 + i.2))) ⊆ O (kk y)
  let BB : ∀ y : X, Set (K (kk y)).lim.Carrier × ℝ → Set X := fun y i =>
    Subtype.val ⁻¹' ((K (kk y)).lim.toSpaceTime ''
      (i.1 ×ˢ (Subtype.val ⁻¹' Ioo (((q y).2 : ℝ) - i.2) ((q y).2 + i.2))))
  have hB : ∀ y, (𝓝 y).HasBasis (pp y) (BB y) := by
    intro y
    have h0 : (𝓝 ((q y).2 : ℝ)).HasBasis (fun ε : ℝ => 0 < ε)
        (fun ε => Ioo (((q y).2 : ℝ) - ε) ((q y).2 + ε)) :=
      (Metric.nhds_basis_ball (x := ((q y).2 : ℝ))).congr (fun _ => Iff.rfl)
        fun ε _ => Real.ball_eq_Ioo _ _
    have hbt := h0.restrict_subset (mem_interior_iff_mem_nhds.1 (hqi y))
    have hbT := hbt.comap (Subtype.val : (K (kk y)).lim.times → ℝ)
    rw [← nhds_subtype] at hbT
    have hbq : (𝓝 (q y)).HasBasis _ _ := (nhds_basis_opens (q y).1).prod_nhds hbT
    have hby := hbq.map (K (kk y)).lim.toSpaceTime
    rw [(K (kk y)).lim.isOpenEmbedding_toSpaceTime.map_nhds_eq, hq y] at hby
    have hby' := hby.restrict_subset ((hOo (kk y)).mem_nhds (hqO y))
    rw [nhds_subtype]
    exact hby'.comap Subtype.val
  -- weak local compactness: compact chart boxes
  have : WeaklyLocallyCompactSpace X := by
    refine ⟨fun y => ?_⟩
    obtain ⟨⟨V, ε⟩, ⟨⟨⟨hpV, hV⟩, hε, hεT⟩, hVO⟩, -⟩ := (hB y).mem_iff.1 univ_mem
    have : LocallyCompactSpace (K (kk y)).lim.Carrier :=
      Manifold.locallyCompact_of_finiteDimensional (𝓡 (K (kk y)).lim.dim)
    obtain ⟨Kc, hKn, hKV, hKc⟩ := local_compact_nhds (hV.mem_nhds hpV)
    have hsub : Icc (((q y).2 : ℝ) - ε / 2) ((q y).2 + ε / 2) ⊆
        Ioo (((q y).2 : ℝ) - ε) ((q y).2 + ε) :=
      Icc_subset_Ioo (by linarith) (by linarith)
    have hIc : IsCompact (Subtype.val ⁻¹' Icc (((q y).2 : ℝ) - ε / 2) ((q y).2 + ε / 2) :
        Set (K (kk y)).lim.times) := by
      rw [Subtype.isCompact_iff, Subtype.image_preimage_coe, inter_eq_right.2 (hsub.trans hεT)]
      exact isCompact_Icc
    have hIn' : (Subtype.val ⁻¹' Icc (((q y).2 : ℝ) - ε / 2) ((q y).2 + ε / 2) :
        Set (K (kk y)).lim.times) ∈ 𝓝 (q y).2 :=
      continuous_subtype_val.continuousAt.preimage_mem_nhds
        (Icc_mem_nhds (by linarith) (by linarith))
    have hSX : (K (kk y)).lim.toSpaceTime '' (Kc ×ˢ (Subtype.val ⁻¹'
        Icc (((q y).2 : ℝ) - ε / 2) ((q y).2 + ε / 2))) ⊆ X :=
      ((image_mono (prod_mono hKV (preimage_mono hsub))).trans hVO).trans (hOX _)
    have hSc : IsCompact ((K (kk y)).lim.toSpaceTime '' (Kc ×ˢ (Subtype.val ⁻¹'
        Icc (((q y).2 : ℝ) - ε / 2) ((q y).2 + ε / 2)))) :=
      (hKc.prod hIc).image (K (kk y)).lim.isOpenEmbedding_toSpaceTime.continuous
    have hSn : (K (kk y)).lim.toSpaceTime '' (Kc ×ˢ (Subtype.val ⁻¹'
        Icc (((q y).2 : ℝ) - ε / 2) ((q y).2 + ε / 2))) ∈ 𝓝 (y : (P none).flow.SpaceTime) := by
      rw [← hq y]
      exact (K (kk y)).lim.isOpenEmbedding_toSpaceTime.isOpenMap.image_mem_nhds
        (prod_mem_nhds hKn hIn')
    refine ⟨Subtype.val ⁻¹' _, ?_, continuous_subtype_val.continuousAt.preimage_mem_nhds hSn⟩
    rw [Subtype.isCompact_iff, Subtype.image_preimage_coe, inter_eq_right.2 hSX]
    exact hSc
  -- the refinement
  obtain ⟨α, c, r, hp, hcov, hLF⟩ := refinement_of_locallyCompact_sigmaCompact_of_nhds_basis hB
  have hVo : ∀ a, IsOpen (r a).1 := fun a => (hp a).1.1.2
  have hTs : ∀ a, Ioo (((q (c a)).2 : ℝ) - (r a).2) ((q (c a)).2 + (r a).2) ⊆
      (K (kk (c a))).lim.times := fun a => (hp a).1.2.2
  have hTo : ∀ a, ∀ s ∈ Ioo (((q (c a)).2 : ℝ) - (r a).2) ((q (c a)).2 + (r a).2),
      Ioo (((q (c a)).2 : ℝ) - (r a).2) ((q (c a)).2 + (r a).2) ∈
        𝓝[(K (kk (c a))).lim.times] s :=
    fun a s hs => mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hs.1 hs.2)
  let K' : α → ConvergenceChart (fun o => P (o.map f)) (C.reindex (Option.map f)) J := fun a =>
    (K (kk (c a))).restrict ⟨(r a).1, hVo a⟩
      (Ioo (((q (c a)).2 : ℝ) - (r a).2) ((q (c a)).2 + (r a).2)) (hTs a) ordConnected_Ioo (hTo a)
  have hrange : ∀ a, range (K' a).lim.toSpaceTime = (K (kk (c a))).lim.toSpaceTime ''
      ((r a).1 ×ˢ (Subtype.val ⁻¹' Ioo (((q (c a)).2 : ℝ) - (r a).2) ((q (c a)).2 + (r a).2))) :=
    fun a => RegularChart.range_toSpaceTime_restrictOpen (K (kk (c a))).lim ⟨(r a).1, hVo a⟩
      (Ioo (((q (c a)).2 : ℝ) - (r a).2) ((q (c a)).2 + (r a).2)) (hTs a) ordConnected_Ioo (hTo a)
  have hne : ∀ a, (BB (c a) (r a)).Nonempty := fun a =>
    ⟨c a, q (c a), ⟨(hp a).1.1.1, by linarith [(hp a).1.2.1], by linarith [(hp a).1.2.1]⟩,
      hq (c a)⟩
  have hαc : Countable α := Set.countable_univ_iff.mp (hLF.countable_univ hne)
  have hfam : (fun a => (Subtype.val : X → _) ⁻¹' range (K' a).lim.toSpaceTime) =
      fun a => BB (c a) (r a) := by
    funext a
    rw [hrange a]
  have hU : (⋃ a, range (K' a).lim.toSpaceTime) = X := by
    refine subset_antisymm (iUnion_subset fun a => ?_) fun z hz => ?_
    · rw [hrange a]
      exact (hp a).2.trans (hOX _)
    · have hz' : (⟨z, hz⟩ : X) ∈ ⋃ a, BB (c a) (r a) := by
        rw [hcov]
        exact mem_univ _
      obtain ⟨a, ha⟩ := mem_iUnion.1 hz'
      refine mem_iUnion.2 ⟨a, ?_⟩
      rw [hrange a]
      exact ha
  have hLF' : LocallyFinite (fun a => (Subtype.val : X → _) ⁻¹' range (K' a).lim.toSpaceTime) := by
    rw [hfam]
    exact hLF
  -- the refinement's index type lives in the universe of `X`; move it to `Type` (it is countable)
  have hsmall : Small.{0} α := Countable.toSmall α
  let e : Shrink.{0} α ≃ α := (@equivShrink α hsmall).symm
  refine ⟨Shrink.{0} α, e.injective.countable, fun i => K' (e i), ?_,
    hLF'.comp_injective e.injective, fun i => isOpen_Ioo⟩
  rw [← hU]
  exact e.surjective.iUnion_comp fun a => range (K' a).lim.toSpaceTime

/-- **The locally finite refinement by restricted members below the top** (A2-C, the form used by
the atlas theorem): `exists_locallyFinite_restrict_of_interior` under `Setting` along `f`, for a
set `X` below `sup I^∞`, the interior chart times coming from IC-119's
`ConvergenceChart.mem_interior_times`. -/
theorem exists_locallyFinite_restrict {H : ℝ≥0} {f : ℕ → ℕ}
    (hS : Setting (fun o => P (o.map f)) (C.reindex (Option.map f)) J H)
    (hI : (P none).times.OrdConnected) (hIn : (P none).times.Nontrivial)
    (X : Set (P none).flow.SpaceTime) (hXR : X ⊆ (P none).flow.regularPart)
    (hXb : ∀ z ∈ X, ∃ s ∈ I none, (z.time : ℝ) < s)
    (O : ℕ → Set (P none).flow.SpaceTime) (hOo : ∀ k, IsOpen (O k)) (hOX : ∀ k, O k ⊆ X)
    (hXO : X ⊆ ⋃ k, O k)
    (K : ℕ → ConvergenceChart (fun o => P (o.map f)) (C.reindex (Option.map f)) J)
    (hKO : ∀ k, O k ⊆ range (K k).lim.toSpaceTime) :
    ∃ (ι : Type) (_ : Countable ι)
      (K' : ι → ConvergenceChart (fun o => P (o.map f)) (C.reindex (Option.map f)) J),
      (⋃ α, range (K' α).lim.toSpaceTime) = X ∧
      LocallyFinite (fun α => (Subtype.val : X → _) ⁻¹' range (K' α).lim.toSpaceTime) ∧
      ∀ α, IsOpen (K' α).lim.times :=
  exists_locallyFinite_restrict_of_interior hI hIn X hXR O hOo hOX hXO K hKO fun k q hqX => by
    obtain ⟨s, hs, hts⟩ := hXb _ hqX
    have heq : (P none).times = I none := (P none).subset.antisymm (hS.fullyDefined none)
    have hs' : s ∈ (P none).times := by
      rw [heq]
      exact hs
    exact (K k).mem_interior_times hS q.1 q.2.2 hs' hts

/-- **The empty atlas** of an empty domain: the conclusion of the frozen `thm921_atlas` along `f`
with `ι = Empty` (the transitions, (b) and (d) clauses hold vacuously). -/
theorem atlas_of_eq_empty {f : ℕ → ℕ} (X : Set (P none).flow.SpaceTime) (hX : X = ∅) :
    ∃ (ι : Type) (_ : Countable ι)
      (K : ι → ConvergenceChart (fun o => P (o.map f)) (C.reindex (Option.map f)) J),
      (⋃ α, range (K α).lim.toSpaceTime) = X ∧
      LocallyFinite (fun α => (Subtype.val : X → _) ⁻¹' range (K α).lim.toSpaceTime) ∧
      (∀ α β, TransitionsTendstoId (K α) (K β)) ∧
      (∀ α β, HeatKernelPairTendsto (K α) (K β)) ∧ (∀ α, TimewiseTendsto (K α)) :=
  ⟨Empty, inferInstance, Empty.elim, by rw [hX, iUnion_of_empty], locallyFinite_of_finite _,
    fun α => α.elim, fun α => α.elim, fun α => α.elim⟩

end Bamler.MetricFlow.SmoothConvergence
