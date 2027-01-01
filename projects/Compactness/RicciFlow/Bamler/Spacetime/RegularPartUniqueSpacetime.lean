/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Spacetime.RegularPartUniqueHeat
import RicciFlow.Bamler.Spacetime.RegularPartUnconditional

/-!
# Theorem 9.12's uniqueness sentence: the smooth structure, `∂_𝔱` and `g`

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, journal
Theorem 9.12 (TeX `synthflow31-arxiv-2.tex` l.4969–4990): its closing sentence (l.4989), (b)
(l.4975–4976) and (c) (l.4977–4978); Claim 9.12.1 (l.5064–5066, proof to l.5089); Definition
9.11 (l.4951–4966). Lane U2 (scout S-912U, route F, items 4–5), checkpoint **U2-C**, on top of
lane U1 (`RegularPartUnique`) and checkpoints U2-A and U2-B (`RegularPartUniqueCore`,
`RegularPartUniqueHeat`).

The closing sentence says that (a)–(c) determine the smooth structure of `R`, `∂_𝔱` and `g`. A
competing structure is `𝓢 : RicciFlowSpacetime I F.regularPart` (the subspace topology of `R` is
in the type) with the flow's time function (`htime`). As in U2-B, (b) and (c) are read
chart-wise in the forms of Definition 9.11 (3) and (4) (l.4957, l.4958): the hypotheses `hb` and
`hc`. "Determine" is mutual `Compatible` between the charts of `𝓢`, retimed to the flow's time
function (`SpacetimeChart.retime`), and the library's charts: transitions `(y, s) ↦ (χ y, s)`
with one `C^∞` local diffeomorphism `χ` for all nearby times (so `∂_𝔱` corresponds) that pulls
back `g` at each of these times.

## Main results

- `SpacetimeChart.retime_apply`, `SpacetimeChart.compatible_retime_iff`,
  `SpacetimeChart.regularPartSlice_retime`: the `retime` API (R-U1 A4).
- `SpacetimeChart.compatible_toRegularPartChart_retime` (forward) and
  `RegularChart.toRegularPartChart_compatible_retime` (reverse): for a flow that attains its
  initial data, a chart with `hb` and `hc` and a restricted regular chart are compatible.
- `InitialDataAttainment.compatible_of_chartwise` and `IsHConcentrated.compatible_of_chartwise`:
  **the closing sentence** (S-912U's planned statements, after U1's renames): every chart of `𝓢`
  and every chart of the library's structure are compatible both ways.
- `IsHConcentrated.exists_union_of_chartwise`: the one-structure form. Both atlases together
  are one Ricci flow spacetime structure on `R` with the flow's time function.

## Route

Forward: U2-B's Claim 9.12.1 (`exists_timeIndependentTransition`) gives one map `χ'` with
`κ(a, s) = ψ(χ' a, s)` near `(y, t)`. By injectivity of `ψ` it agrees with U1's slice transition
`χ` at `t`, and at each nearby time `s` with U1's slice transition at `s`; the metric follows
(`EventuallyEq.mfderiv_eq`). Reverse (S-912U route F, item 4): U1's reverse transition `χ'` at
`t` inverts `χ` on `V ∩ χ'⁻¹(interior U)` by injectivity of `ψ`, so `ψ(b, s) = κ(χ' b, s)` for
nearby `s`; the metric is as before, with U1's reverse lemma. The heat-flow argument runs once.

R-U1 A5: the two headlines are chart-pairwise. They use neither `𝓢.exists_mem_range` nor
`𝓢.compatible`, since mutual compatibility of a pair needs no cover. The cover (from the
library's atlas) and `𝓢.compatible` enter in `exists_union_of_chartwise`.

## Labels

The headlines and `exists_union_of_chartwise` are **C**, on the ground of Theorem 9.12(a) (IC-31,
R-UNC): the paper assumes only a metric flow over a left-open `I`, and they add
`InitialDataAttainment F` or `F.IsHConcentrated H`. The forward and reverse compatibility lemmas (E5
and E6 of R-U2), the two directions, carry the same ground; the `retime` API is **P**. The
chart-wise readings of (b) and (c) and "the same structure is mutual `Compatible`" are disclosed,
not corrected. No new K and no new public `def`. Ledger clause for the closing sentence: C for
`H`-concentrated flows and under `InitialDataAttainment`; for general flows the recorded paper gap
(S-TI3/V-TI3), deferred.

## Gaps

- **The base-time step** (l.5078–5080) is the hypothesis `InitialDataAttainment`, which fails
  for the ghost-sheet flow (S-TI3/V-TI3). For general metric flows the closing sentence is the
  recorded paper gap (S-TI3/V-TI3), deferred; it is not refuted.
- **R-U1 A9, no witness that (c) is needed.** R-MS's translated chart satisfies (a) and (b) with
  another `∂_𝔱`. That witness, or any non-identity transition, is not formalized here. It is a
  gap.
-/

open Set Filter Topology Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature RicciFlow.Geometry
open DifferentialGeometry.Analysis.Parabolic (IsHeatOn)
open RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

universe u

namespace Bamler.MetricFlow

variable {I : Set ℝ} {F : MetricFlow.{u} I}

/-! ### The `retime` API (R-U1 A4) -/

/-- A retimed chart has the values of the original chart (R-U1 A4; `retime` is U1's). -/
@[simp] theorem _root_.RicciFlow.Geometry.SpacetimeChart.retime_apply {𝓜 : Type u}
    [TopologicalSpace 𝓜] {τ τ' : 𝓜 → ℝ} (κ : SpacetimeChart I 𝓜 τ) (h : ∀ x, τ' x = τ x)
    (p : κ.Carrier × κ.times) : κ.retime h p = κ p :=
  rfl

/-- Retimed charts are compatible exactly when the charts are: `Compatible` does not see the
time function (R-U1 A4). -/
theorem _root_.RicciFlow.Geometry.SpacetimeChart.compatible_retime_iff {𝓜 : Type u}
    [TopologicalSpace 𝓜] {τ τ' : 𝓜 → ℝ} {κ κ' : SpacetimeChart I 𝓜 τ} (h h' : ∀ x, τ' x = τ x) :
    (κ.retime h).Compatible (κ'.retime h') ↔ κ.Compatible κ' :=
  Iff.rfl

/-- The slice maps of a retimed chart of `R` are the chart's (R-U1 A4; `regularPartSlice` is
U1's cast slice map). -/
theorem _root_.RicciFlow.Geometry.SpacetimeChart.regularPartSlice_retime
    {τ τ' : F.regularPart → ℝ} (κ : SpacetimeChart I F.regularPart τ) (h : ∀ x, τ' x = τ x)
    (hτ : ∀ x, τ x = ((x : F.SpaceTime).time : ℝ)) (s : κ.times) (y : κ.Carrier) :
    (κ.retime h).regularPartSlice (fun x => (h x).trans (hτ x)) s y =
      κ.regularPartSlice hτ s y :=
  rfl

variable {τ : F.regularPart → ℝ}

/-! ### Compatibility, both directions -/

/-- **Forward compatibility** (journal Theorem 9.12, closing sentence, TeX l.4989; lane U2,
checkpoint U2-C). Let `F` attain its initial data and `κ` be a chart of a structure on `R` with
the flow's time function satisfying (b) and (c) chart-wise (`hb`, `hc`). Then `κ`, retimed, is
compatible with the restricted chart of every regular chart `ψ`: near each common point one
`C^∞` map `χ` gives `κ(a, s) = ψ(χ a, s)` for all nearby times and pulls `g_ψ` back to `g_κ`. -/
theorem _root_.RicciFlow.Geometry.SpacetimeChart.compatible_toRegularPartChart_retime
    (hatt : F.InitialDataAttainment) (κ : SpacetimeChart I F.regularPart τ)
    (hτ : ∀ x, τ x = ((x : F.SpaceTime).time : ℝ))
    (hb : ∀ (s : κ.times) (p : κ.Carrier), ∃ U ∈ 𝓝 p, ∀ a ∈ U, ∀ b ∈ U,
      edist (κ.regularPartSlice hτ s a) (κ.regularPartSlice hτ s b) =
        riemannianEDistOf (I := 𝓡 κ.dim) (κ.metric s) a b)
    (hc : ∀ (J : Set ℝ) (hJ : J ⊆ κ.times), J.OrdConnected → (∀ t ∈ J, ∃ s ∈ J, s < t) →
      ∀ u : (F.restrict (hJ.trans κ.times_subset)).HeatFlow,
        (∃ C : ℝ, ∀ t y, |u.value t y| ≤ C) →
      ∀ v : ℝ → κ.Carrier → ℝ,
        (∀ (t : ℝ) (ht : t ∈ J) (y : κ.Carrier),
          v t y = u.value ⟨t, ht⟩ (κ.regularPartSlice hτ ⟨t, hJ ht⟩ y)) →
        ∀ c ∈ J, ∀ d ∈ J, ∀ hcd : c ≤ d,
          IsHeatOn (RealTimeInterval.closed c d hcd) (leviCivitaFamily κ.metric) v)
    (ψ : F.RegularChart) :
    (κ.retime fun x => (hτ x).symm).Compatible ψ.toRegularPartChart := by
  rintro ⟨y, ⟨t, htκ⟩⟩ ⟨z, ⟨t', htψ', htψI⟩⟩ hpq
  have hpq' : ((κ (y, ⟨t, htκ⟩) : F.regularPart) : F.SpaceTime) =
      ψ.toSpaceTime (z, ⟨t', htψ'⟩) := congrArg Subtype.val hpq
  have htt' : t' = t := by
    have h : (((ψ.toSpaceTime (z, ⟨t', htψ'⟩)).time : ℝ)) =
        ((((κ (y, ⟨t, htκ⟩) : F.regularPart) : F.SpaceTime).time : ℝ)) :=
      (congrArg (fun q : F.SpaceTime => (q.time : ℝ)) hpq').symm
    exact h.trans ((hτ _).symm.trans (κ.time_toFun (y, ⟨t, htκ⟩)))
  subst t'
  obtain ⟨-, χ, U₀, hU₀, hyU₀, hχy, hχ, hdiff, -⟩ :=
    κ.exists_sliceTransition_regularChart_isometry hτ ψ htκ htψ' (hb ⟨t, htκ⟩) hpq'
  obtain ⟨χ', U', hU', J, hJ, hχ'⟩ :=
    κ.exists_timeIndependentTransition hatt hτ hb hc ψ htκ ⟨htψ', htψI⟩ hpq'
  have htJ : t ∈ J := mem_of_mem_nhdsWithin (κ.times_subset htκ) hJ
  have hagree : ∀ a ∈ U' ∩ U₀, χ' a = χ a := by
    intro a ha
    have h := (hχ' a ha.1 t htκ htψ' htJ).symm.trans (hχ a ha.2)
    exact congrArg Prod.fst (ψ.injective_toSpaceTime h)
  set U := interior U' ∩ U₀ with hUdef
  have hUopen : IsOpen U := isOpen_interior.inter hU₀
  have hyU : y ∈ U := ⟨mem_interior_iff_mem_nhds.2 hU', hyU₀⟩
  have hUsub : U ⊆ U' ∩ U₀ := fun a ha => ⟨interior_subset ha.1, ha.2⟩
  set J' := J ∩ κ.times ∩ ψ.openTimes with hJ'def
  have hJ' : J' ∈ 𝓝[I] t :=
    inter_mem (inter_mem hJ (κ.times_mem_nhdsWithin t htκ))
      (ψ.openTimes_mem_nhdsWithin t ⟨htψ', htψI⟩)
  have hform : ∀ a ∈ U, ∀ (s : ℝ) (hsκ : s ∈ κ.times) (hsψ : s ∈ ψ.times), s ∈ J →
      ((κ (a, ⟨s, hsκ⟩) : F.regularPart) : F.SpaceTime) = ψ.toSpaceTime (χ a, ⟨s, hsψ⟩) := by
    intro a ha s hsκ hsψ hsJ
    rw [← hagree a (hUsub ha)]
    exact hχ' a (hUsub ha).1 s hsκ hsψ hsJ
  refine ⟨χ, U, J', hUopen, hyU, hχy, hJ', fun s hs => hs.1.2, fun s hs => hs.2,
    fun x => hdiff ⟨x.1, (hUsub x.2).2⟩, ?_, ?_⟩
  · intro s hs
    have main : ∀ a : κ.Carrier, a ∈ U → ∀ v w : TangentSpace (𝓡 κ.dim) a,
        (ψ.metric s).inner (χ a) (mfderiv (𝓡 κ.dim) (𝓡 ψ.dim) χ a v)
          (mfderiv (𝓡 κ.dim) (𝓡 ψ.dim) χ a w) = (κ.metric s).inner a v w := by
      intro a ha v w
      obtain ⟨-, χs, Us, hUs, haUs, hχsa, hχs, -, hisos⟩ :=
        κ.exists_sliceTransition_regularChart_isometry hτ ψ hs.1.2 hs.2.1 (hb ⟨s, hs.1.2⟩)
          (hform a ha s hs.1.2 hs.2.1 hs.1.1)
      have hev : χ =ᶠ[𝓝 a] χs := by
        filter_upwards [hUopen.mem_nhds ha, hUs.mem_nhds haUs] with b hbU hbUs
        have h := (hform b hbU s hs.1.2 hs.2.1 hs.1.1).symm.trans (hχs b hbUs)
        exact congrArg Prod.fst (ψ.injective_toSpaceTime h)
      have hmv : mfderiv (𝓡 κ.dim) (𝓡 ψ.dim) χ a v = mfderiv (𝓡 κ.dim) (𝓡 ψ.dim) χs a v := by
        rw [hev.mfderiv_eq]
        rfl
      have hmw : mfderiv (𝓡 κ.dim) (𝓡 ψ.dim) χ a w = mfderiv (𝓡 κ.dim) (𝓡 ψ.dim) χs a w := by
        rw [hev.mfderiv_eq]
        rfl
      have h := hisos a haUs v w
      rw [hχsa] at h
      rw [hmv, hmw]
      exact h
    exact main
  · intro a ha s hsκ hsψ hsJ
    exact Subtype.ext (hform a ha s hsκ hsψ.1 hsJ.1.1)

/-- **Reverse compatibility, by injectivity** (journal Theorem 9.12, closing sentence, TeX
l.4989; S-912U route F, item 4; checkpoint U2-C). Under the hypotheses of
`SpacetimeChart.compatible_toRegularPartChart_retime`, the restricted chart of `ψ` is compatible
with `κ` retimed. The transition is U1's reverse slice transition at the common time. It inverts
the forward one by injectivity of `ψ`, so the heat-flow argument does not run again. -/
theorem RegularChart.toRegularPartChart_compatible_retime (hatt : F.InitialDataAttainment)
    (ψ : F.RegularChart) (κ : SpacetimeChart I F.regularPart τ)
    (hτ : ∀ x, τ x = ((x : F.SpaceTime).time : ℝ))
    (hb : ∀ (s : κ.times) (p : κ.Carrier), ∃ U ∈ 𝓝 p, ∀ a ∈ U, ∀ b ∈ U,
      edist (κ.regularPartSlice hτ s a) (κ.regularPartSlice hτ s b) =
        riemannianEDistOf (I := 𝓡 κ.dim) (κ.metric s) a b)
    (hc : ∀ (J : Set ℝ) (hJ : J ⊆ κ.times), J.OrdConnected → (∀ t ∈ J, ∃ s ∈ J, s < t) →
      ∀ u : (F.restrict (hJ.trans κ.times_subset)).HeatFlow,
        (∃ C : ℝ, ∀ t y, |u.value t y| ≤ C) →
      ∀ v : ℝ → κ.Carrier → ℝ,
        (∀ (t : ℝ) (ht : t ∈ J) (y : κ.Carrier),
          v t y = u.value ⟨t, ht⟩ (κ.regularPartSlice hτ ⟨t, hJ ht⟩ y)) →
        ∀ c ∈ J, ∀ d ∈ J, ∀ hcd : c ≤ d,
          IsHeatOn (RealTimeInterval.closed c d hcd) (leviCivitaFamily κ.metric) v) :
    ψ.toRegularPartChart.Compatible (κ.retime fun x => (hτ x).symm) := by
  rintro ⟨z, ⟨t', htψ', htψI⟩⟩ ⟨y, ⟨t, htκ⟩⟩ hpq
  have hpq' : ψ.toSpaceTime (z, ⟨t', htψ'⟩) =
      ((κ (y, ⟨t, htκ⟩) : F.regularPart) : F.SpaceTime) := congrArg Subtype.val hpq
  have htt' : t' = t := by
    have h : (((ψ.toSpaceTime (z, ⟨t', htψ'⟩)).time : ℝ)) =
        ((((κ (y, ⟨t, htκ⟩) : F.regularPart) : F.SpaceTime).time : ℝ)) :=
      congrArg (fun q : F.SpaceTime => (q.time : ℝ)) hpq'
    exact h.trans ((hτ _).symm.trans (κ.time_toFun (y, ⟨t, htκ⟩)))
  subst t'
  -- the forward time-independent transition `χ` near `y`
  obtain ⟨χ, U, hU, J, hJ, hχ⟩ :=
    κ.exists_timeIndependentTransition hatt hτ hb hc ψ htκ ⟨htψ', htψI⟩ hpq'.symm
  have htJ : t ∈ J := mem_of_mem_nhdsWithin (κ.times_subset htκ) hJ
  -- the reverse slice transition `χ'` at the time `t` (U1)
  obtain ⟨-, χ', V, hV, hzV, hχ'z, hχ', hdiff', -⟩ :=
    ψ.exists_sliceTransition_spacetimeChart_isometry κ hτ htψ' htκ (hb ⟨t, htκ⟩) hpq'
  have hχ'c : ContinuousOn χ' V := hdiff'.contMDiffOn.continuousOn
  set V' := V ∩ χ' ⁻¹' interior U with hV'def
  have hV'o : IsOpen V' := hχ'c.isOpen_inter_preimage hV isOpen_interior
  have hzU : χ' z ∈ interior U := by
    rw [hχ'z]
    exact mem_interior_iff_mem_nhds.2 hU
  have hzV' : z ∈ V' := ⟨hzV, hzU⟩
  -- injectivity of `ψ` at time `t`: `χ ∘ χ' = id` on `V'`
  have hinv : ∀ b ∈ V', χ (χ' b) = b := by
    intro b hbV
    have h1 := hχ (χ' b) (interior_subset hbV.2) t htκ htψ' htJ
    have h2 := hχ' b hbV.1
    exact congrArg Prod.fst (ψ.injective_toSpaceTime (h1.symm.trans h2.symm))
  have hform : ∀ b ∈ V', ∀ (s : ℝ) (hsψ : s ∈ ψ.times) (hsκ : s ∈ κ.times), s ∈ J →
      ψ.toSpaceTime (b, ⟨s, hsψ⟩) = ((κ (χ' b, ⟨s, hsκ⟩) : F.regularPart) : F.SpaceTime) := by
    intro b hbV s hsψ hsκ hsJ
    have h := hχ (χ' b) (interior_subset hbV.2) s hsκ hsψ hsJ
    rw [hinv b hbV] at h
    exact h.symm
  set J' := J ∩ ψ.openTimes ∩ κ.times with hJ'def
  have hJ' : J' ∈ 𝓝[I] t :=
    inter_mem (inter_mem hJ (ψ.openTimes_mem_nhdsWithin t ⟨htψ', htψI⟩))
      (κ.times_mem_nhdsWithin t htκ)
  refine ⟨χ', V', J', hV'o, hzV', hχ'z, hJ', fun s hs => hs.1.2, fun s hs => hs.2,
    fun b => hdiff' ⟨b.1, b.2.1⟩, ?_, ?_⟩
  · intro s hs
    have main : ∀ b : ψ.Carrier, b ∈ V' → ∀ v w : TangentSpace (𝓡 ψ.dim) b,
        (κ.metric s).inner (χ' b) (mfderiv (𝓡 ψ.dim) (𝓡 κ.dim) χ' b v)
          (mfderiv (𝓡 ψ.dim) (𝓡 κ.dim) χ' b w) = (ψ.metric s).inner b v w := by
      intro b hbV v w
      obtain ⟨-, χs, Vs, hVs, hbVs, hχsb, hχs, -, hisos⟩ :=
        ψ.exists_sliceTransition_spacetimeChart_isometry κ hτ hs.1.2.1 hs.2 (hb ⟨s, hs.2⟩)
          (hform b hbV s hs.1.2.1 hs.2 hs.1.1)
      have hev : χ' =ᶠ[𝓝 b] χs := by
        filter_upwards [hV'o.mem_nhds hbV, hVs.mem_nhds hbVs] with b' hb'V hb'Vs
        have h := (hform b' hb'V s hs.1.2.1 hs.2 hs.1.1).symm.trans (hχs b' hb'Vs)
        exact congrArg Prod.fst (κ.injective (Subtype.val_injective h))
      have hmv : mfderiv (𝓡 ψ.dim) (𝓡 κ.dim) χ' b v = mfderiv (𝓡 ψ.dim) (𝓡 κ.dim) χs b v := by
        rw [hev.mfderiv_eq]
        rfl
      have hmw : mfderiv (𝓡 ψ.dim) (𝓡 κ.dim) χ' b w = mfderiv (𝓡 ψ.dim) (𝓡 κ.dim) χs b w := by
        rw [hev.mfderiv_eq]
        rfl
      have h := hisos b hbVs v w
      rw [hχsb] at h
      rw [hmv, hmw]
      exact h
    exact main
  · intro b hbV s hsψ hsκ hsJ
    exact Subtype.ext (hform b hbV s hsψ.1 hsκ hsJ.1.1)

/-! ### The closing sentence (S-912U's planned statements, after U1's renames) -/

/-- **Journal Theorem 9.12, closing sentence, under `InitialDataAttainment F`** (TeX l.4989;
(b) l.4975–4976, (c) l.4977–4978; S-912U's planned headline). Let `𝓢` be a Ricci flow spacetime
structure on `R` with the flow's time function whose atlas charts satisfy (b) and (c) chart-wise
(`hb`, `hc`: Definition 9.11 (3) and (4)). Then every chart of `𝓢`, retimed, and every chart of
the library's structure are compatible both ways: (a)–(c) determine the smooth structure, `∂_𝔱`
and `g`. -/
theorem InitialDataAttainment.compatible_of_chartwise (hatt : F.InitialDataAttainment)
    (hI : I.OrdConnected) (hIn : I.Nontrivial) (𝓢 : RicciFlowSpacetime I F.regularPart)
    (htime : ∀ x, 𝓢.time x = ((x : F.SpaceTime).time : ℝ))
    (hb : ∀ κ ∈ 𝓢.atlas, ∀ (s : κ.times) (p : κ.Carrier), ∃ U ∈ 𝓝 p, ∀ a ∈ U, ∀ b ∈ U,
      edist (κ.regularPartSlice htime s a) (κ.regularPartSlice htime s b) =
        riemannianEDistOf (I := 𝓡 κ.dim) (κ.metric s) a b)
    (hc : ∀ κ ∈ 𝓢.atlas, ∀ (J : Set ℝ) (hJ : J ⊆ κ.times), J.OrdConnected →
      (∀ t ∈ J, ∃ s ∈ J, s < t) →
      ∀ u : (F.restrict (hJ.trans κ.times_subset)).HeatFlow,
        (∃ C : ℝ, ∀ t y, |u.value t y| ≤ C) →
      ∀ v : ℝ → κ.Carrier → ℝ,
        (∀ (t : ℝ) (ht : t ∈ J) (y : κ.Carrier),
          v t y = u.value ⟨t, ht⟩ (κ.regularPartSlice htime ⟨t, hJ ht⟩ y)) →
        ∀ c ∈ J, ∀ d ∈ J, ∀ hcd : c ≤ d,
          IsHeatOn (RealTimeInterval.closed c d hcd) (leviCivitaFamily κ.metric) v) :
    ∀ κ ∈ 𝓢.atlas, ∀ φ ∈ (hatt.regularPartSpacetime hI hIn).atlas,
      (SpacetimeChart.retime κ fun x => (htime x).symm).Compatible φ ∧
        φ.Compatible (SpacetimeChart.retime κ fun x => (htime x).symm) := by
  rintro κ hκ _ ⟨φ, rfl⟩
  exact ⟨κ.compatible_toRegularPartChart_retime hatt htime (hb κ hκ) (hc κ hκ) φ,
    φ.toRegularPartChart_compatible_retime hatt κ htime (hb κ hκ) (hc κ hκ)⟩

/-- **Journal Theorem 9.12, closing sentence, for `H`-concentrated flows** (TeX l.4989):
`InitialDataAttainment.compatible_of_chartwise` against the library's structure
`hF.regularPartSpacetime`, through `initialDataAttainment_of_isHConcentrated` (IC-31). -/
theorem IsHConcentrated.compatible_of_chartwise {H : ℝ≥0} (hF : F.IsHConcentrated H)
    (hI : I.OrdConnected) (hIn : I.Nontrivial) (𝓢 : RicciFlowSpacetime I F.regularPart)
    (htime : ∀ x, 𝓢.time x = ((x : F.SpaceTime).time : ℝ))
    (hb : ∀ κ ∈ 𝓢.atlas, ∀ (s : κ.times) (p : κ.Carrier), ∃ U ∈ 𝓝 p, ∀ a ∈ U, ∀ b ∈ U,
      edist (κ.regularPartSlice htime s a) (κ.regularPartSlice htime s b) =
        riemannianEDistOf (I := 𝓡 κ.dim) (κ.metric s) a b)
    (hc : ∀ κ ∈ 𝓢.atlas, ∀ (J : Set ℝ) (hJ : J ⊆ κ.times), J.OrdConnected →
      (∀ t ∈ J, ∃ s ∈ J, s < t) →
      ∀ u : (F.restrict (hJ.trans κ.times_subset)).HeatFlow,
        (∃ C : ℝ, ∀ t y, |u.value t y| ≤ C) →
      ∀ v : ℝ → κ.Carrier → ℝ,
        (∀ (t : ℝ) (ht : t ∈ J) (y : κ.Carrier),
          v t y = u.value ⟨t, ht⟩ (κ.regularPartSlice htime ⟨t, hJ ht⟩ y)) →
        ∀ c ∈ J, ∀ d ∈ J, ∀ hcd : c ≤ d,
          IsHeatOn (RealTimeInterval.closed c d hcd) (leviCivitaFamily κ.metric) v) :
    ∀ κ ∈ 𝓢.atlas, ∀ φ ∈ (hF.regularPartSpacetime hI hIn).atlas,
      (SpacetimeChart.retime κ fun x => (htime x).symm).Compatible φ ∧
        φ.Compatible (SpacetimeChart.retime κ fun x => (htime x).symm) := by
  rintro κ hκ _ ⟨φ, rfl⟩
  have hatt := initialDataAttainment_of_isHConcentrated hF
  exact ⟨κ.compatible_toRegularPartChart_retime hatt htime (hb κ hκ) (hc κ hκ) φ,
    φ.toRegularPartChart_compatible_retime hatt κ htime (hb κ hκ) (hc κ hκ)⟩

/-- **The closing sentence, one-structure form** (TeX l.4989; S-912U's planned corollary).
Under the hypotheses of `IsHConcentrated.compatible_of_chartwise`, the charts of `𝓢` (retimed)
and of the library's structure together form one Ricci flow spacetime structure on `R` with the
flow's time function. Its cover comes from the library's atlas, and its `𝓢`–`𝓢` compatibility
from `𝓢.compatible` (R-U1 A5). -/
theorem IsHConcentrated.exists_union_of_chartwise {H : ℝ≥0} (hF : F.IsHConcentrated H)
    (hI : I.OrdConnected) (hIn : I.Nontrivial) (𝓢 : RicciFlowSpacetime I F.regularPart)
    (htime : ∀ x, 𝓢.time x = ((x : F.SpaceTime).time : ℝ))
    (hb : ∀ κ ∈ 𝓢.atlas, ∀ (s : κ.times) (p : κ.Carrier), ∃ U ∈ 𝓝 p, ∀ a ∈ U, ∀ b ∈ U,
      edist (κ.regularPartSlice htime s a) (κ.regularPartSlice htime s b) =
        riemannianEDistOf (I := 𝓡 κ.dim) (κ.metric s) a b)
    (hc : ∀ κ ∈ 𝓢.atlas, ∀ (J : Set ℝ) (hJ : J ⊆ κ.times), J.OrdConnected →
      (∀ t ∈ J, ∃ s ∈ J, s < t) →
      ∀ u : (F.restrict (hJ.trans κ.times_subset)).HeatFlow,
        (∃ C : ℝ, ∀ t y, |u.value t y| ≤ C) →
      ∀ v : ℝ → κ.Carrier → ℝ,
        (∀ (t : ℝ) (ht : t ∈ J) (y : κ.Carrier),
          v t y = u.value ⟨t, ht⟩ (κ.regularPartSlice htime ⟨t, hJ ht⟩ y)) →
        ∀ c ∈ J, ∀ d ∈ J, ∀ hcd : c ≤ d,
          IsHeatOn (RealTimeInterval.closed c d hcd) (leviCivitaFamily κ.metric) v) :
    ∃ 𝓣 : RicciFlowSpacetime I F.regularPart,
      ∃ h𝓣 : ∀ x, 𝓣.time x = ((x : F.SpaceTime).time : ℝ),
        (∀ κ ∈ 𝓢.atlas,
          SpacetimeChart.retime κ (fun x => (h𝓣 x).trans (htime x).symm) ∈ 𝓣.atlas) ∧
        ∀ φ ∈ (hF.regularPartSpacetime hI hIn).atlas, SpacetimeChart.retime φ h𝓣 ∈ 𝓣.atlas := by
  have hatt := initialDataAttainment_of_isHConcentrated hF
  refine ⟨{ time := fun x => ((x : F.SpaceTime).time : ℝ)
            atlas := {φ | ∃ κ ∈ 𝓢.atlas, φ = SpacetimeChart.retime κ fun x => (htime x).symm} ∪
              range RegularChart.toRegularPartChart
            exists_mem_range := fun x => ?_
            compatible := ?_
            t2Space := inferInstance
            ordConnected := hI
            nontrivial := fun _ => hIn }, fun _ => rfl, fun κ hκ => Or.inl ⟨κ, hκ, rfl⟩, ?_⟩
  · obtain ⟨φ, hφ, hx⟩ := (hF.regularPartSpacetime hI hIn).exists_mem_range x
    exact ⟨φ, Or.inr hφ, hx⟩
  · rintro _ (⟨κ, hκ, rfl⟩ | ⟨φ, rfl⟩) _ (⟨κ', hκ', rfl⟩ | ⟨φ', rfl⟩)
    · exact (SpacetimeChart.compatible_retime_iff _ _).2 (𝓢.compatible κ hκ κ' hκ')
    · exact κ.compatible_toRegularPartChart_retime hatt htime (hb κ hκ) (hc κ hκ) φ'
    · exact φ.toRegularPartChart_compatible_retime hatt κ' htime (hb κ' hκ') (hc κ' hκ')
    · exact RegularChart.compatible_toRegularPartChart_of_transitionsTimeIndependent
        hF.transitionsTimeIndependent φ φ'
  · rintro _ ⟨φ, rfl⟩
    exact Or.inr ⟨φ, rfl⟩

end Bamler.MetricFlow

end
