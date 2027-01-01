/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.NashRowRadiusUniqueProof
import RicciFlow.Bamler.MetricFlow.RegularPartSecondCountable
import RicciFlow.Bamler.MetricFlow.NaturalTopology

/-! # The extension child of `NashSubseqRadiusStatement'`, over two local children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_tdrrm`, l.4815 (the countable
set `Q`) and l.4834–4860 (the extension claim), in the general setting `Setting P C W H_n` with
restriction-branch rows `NashSupportRow'`. `NashRowRadiusExtensionStatement'`
(`NashSubseqRadiusProof.lean`) is closed over two local children
(`nashRowRadiusExtension'_of_children`), the `NashSupportRow'` forms of the children of
`noncollapsedRFLimitTdrrmExtension_of_children` (`NoncollapsedRFLimitTdrrmExtension.lean`):

* `NashRowRadiusModulusStatement'` (l.4836–4846): at a point of `ℛ*` below the top, the radii
  along a converging family are uniformly close to those along any family converging to a nearby
  point;
* `NashRowNeighbourhoodSmoothStatement'` (l.4848–4859, Bamler II `SYNConvParabNbhd`, journal
  Theorem 9.24): near a point of `ℛ*(κ ∘ η)` below the top, a family converging along `κ` with
  radii `> ε` at a nearby point puts the point in `ℛ*(κ)`.

Proved here: the choice of `Q` countable and dense in `ℛ` (`ℛ` is second countable,
`secondCountableTopology_regularPart_of_ordConnected`), `ℛ*(κ) ⊆ ℛ` below the top (Lemma 9.23,
`lemma923_chart_uniform_bounded`), the limit at points of `ℛ*(κ)` (the modulus child against a
nearby point of `Q` below the top, then the proved uniqueness child `nashRowRadiusUnique'`), and
the value `0` off `ℛ*(κ)` (`nashRowLiminfRadiusSmooth'` along a further subsequence, the modulus
child along it and the neighbourhood child).

Not used: `NashRowStarCoverStatement'`, `NashTransferCoreStatement'` and its consumers,
`NashRowOriginalRadius*`, assertion (g) of `Lem_tdrrm`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open scoped Topology ENNReal NNReal

universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]

/-! ## The children -/

variable (E) in
/-- **Child: the radius modulus at a point of `ℛ*` below the top** (l.4836–4846), in the general
setting. Let `x ∈ ℛ*` lie below a later limit time and let row points `ys` converge to `x` within
`C`. For every `ε > 0` there is a neighbourhood `U` of `x` such that, for every `q ∈ U` and every
family `zs` converging to `q` within `C`, eventually `|r_Rm(ys_k) - r_Rm(zs_k)| ≤ ε` (in `[0, ∞]`).
Along a subsequence `κ`, apply it to the reindexed family (`Setting.comp_strictMono`).

*Why true.* As in `NoncollapsedRFLimitTdrrmRadiusModulusStatement`: by the uniform chart clause
of Lemma 9.23 (`lemma923_chart_uniform_bounded`, `uniformChartAt_of_export`) a fixed
neighbourhood of `x` is covered, along a further subsequence of every subsequence, by a
convergence chart with images below a limit time and maps `ψ_k` eventually `2`-Lipschitz (Bamler
II, Theorem 9.21 (a)). Take `U` of small chart diameter and time width. Families converging to
`x` and `q ∈ U` are eventually close to `ψ_k` of chart points; the Nash rows keep their points
on interior windows (`NashSupportRow'.interior_worldline`, `NashSupportRow'.slice_edist`,
`tendsto_edist_of_interior_worldline`), so the row distance is eventually `< 2 diam U + o(1)`
and the time gap `< width U + o(1)`. `r_Rm` is `1`-Lipschitz in space with `|∂_t r_Rm²| ≤ C(n)`
(`curvatureRadius_liminf_limsup_eq_of_tendsto`, with `NashSupportRow'.isSolutionOn_solution`);
by the subsequence principle the bound holds along the whole sequence. If a row is flat its radii
are `⊤` and both inequalities are trivial. Port of
`noncollapsedRFLimitTdrrmRadiusModulus` (`NoncollapsedRFLimitTdrrmRadiusModulus.lean`, 715
lines) with the J246 row counterparts; est. 400–600 lines, split first. -/
def NashRowRadiusModulusStatement' : Prop :=
  ∀ {I : Option ℕ → Set ℝ} (P : ∀ o, MetricFlowPair.{u} (I o)) {A : Set ℝ}
    (C : MetricFlow.Correspondence.{u, u} (fun o => (P o).flow) A) (W : Set ℝ)
    (hS : Setting P C W (bamlerHn (Module.finrank ℝ E))) (hIn : ∀ o, (P o).times.Nontrivial),
    ∀ (τ₀ Y₀ : ℝ), 0 < τ₀ → ∀ ρ : ∀ k, NashSupportRow'.{u} E τ₀ Y₀ (P (some k)),
    (∃ T : ℝ, ∀ k, (ρ k).top ≤ T) →
    ∀ x : (P none).flow.SpaceTime, (∃ s ∈ (P none).times, (x.time : ℝ) < s) →
    x ∈ smoothSet C W hS.ordConnected_times hIn hS.regularPartsCompatible' →
    ∀ ys : ∀ k, (P (some k)).flow.SpaceTime,
      C.PointConvergesWithin (fun o => (extend x ys o).time) (fun o => (extend x ys o).point) W →
    ∀ ε : ℝ≥0∞, 0 < ε → ∃ U ∈ 𝓝 x, ∀ q ∈ U, ∀ zs : ∀ k, (P (some k)).flow.SpaceTime,
      C.PointConvergesWithin (fun o => (extend q zs o).time) (fun o => (extend q zs o).point) W →
      ∀ᶠ k in atTop, (ρ k).radius (ys k) ≤ (ρ k).radius (zs k) + ε ∧
        (ρ k).radius (zs k) ≤ (ρ k).radius (ys k) + ε

variable (E) in
/-- **Child: smooth convergence spreads from nearby points of large radius** (l.4848–4859,
Bamler II `SYNConvParabNbhd`, journal Theorem 9.24, `synthflow31-arxiv-2.tex` l.6202), in the
general setting. Along a strict subsequence `κ`, let `x` lie below a later limit time with
`x ∈ ℛ*(κ ∘ η)` for a further strict subsequence `η`, and `ε > 0`. There is a neighbourhood `U`
of `x` such that, if some family `zs` converges along `κ` to a point `q ∈ U` with eventually
`r_Rm(zs_k) > ε`, then `x ∈ ℛ*(κ)`.

*Why true.* As in `NoncollapsedRFLimitTdrrmNeighbourhoodSmoothStatement`: the rows are smooth
Ricci flows, so the backward parabolic neighbourhoods `P°(zs_k; D, -T⁻, T⁺)` with `D, T^± ≤ c ε`
are unscathed with `|Rm| ≤ ε⁻²`; the noncollapsing comes from the pole bound `Y₀` and the
bounded pole times (`NashSupportRow'`, Bamler I `HKThmNLC`, as in `nashRowLiminfRadiusSmooth'`),
and Theorem 9.24 along `κ` gives `P°(q; D, -T⁻, T*) ⊆ ℛ*(κ)`. Since `x ∈ ℛ` (Lemma 9.23) lies
below the top, a small chart box `U` at `x` puts `x` in that neighbourhood (if `t(q) < t(x)`,
assertion (a) of 9.24 at the worldline point `x(t(q))`, which survives to `t(x)`, forces
`T* > t(x) - t(q)`). If `ε = ⊤` the hypothesis `ε < r_Rm(zs_k)` is false. Port of the child of
`noncollapsedRFLimitTdrrmNeighbourhood_of_child` (`NoncollapsedRFLimitTdrrmNeighbourhood.lean`);
rests on Theorem 9.24; est. 300–500 lines, split first. -/
def NashRowNeighbourhoodSmoothStatement' : Prop :=
  ∀ {I : Option ℕ → Set ℝ} (P : ∀ o, MetricFlowPair.{u} (I o)) {A : Set ℝ}
    (C : MetricFlow.Correspondence.{u, u} (fun o => (P o).flow) A) (W : Set ℝ)
    (hS : Setting P C W (bamlerHn (Module.finrank ℝ E))) (hIn : ∀ o, (P o).times.Nontrivial),
    ∀ (τ₀ Y₀ : ℝ), 0 < τ₀ → ∀ ρ : ∀ k, NashSupportRow'.{u} E τ₀ Y₀ (P (some k)),
    (∃ T : ℝ, ∀ k, (ρ k).top ≤ T) →
    ∀ (κ η : ℕ → ℕ) (hκ : StrictMono κ) (hη : StrictMono η),
    ∀ x : (P none).flow.SpaceTime, (∃ s ∈ (P none).times, (x.time : ℝ) < s) →
    x ∈ smoothSet (C.reindex (Option.map (κ ∘ η))) W
      (hS.comp_strictMono (hκ.comp hη)).ordConnected_times (fun o => hIn (o.map (κ ∘ η)))
      (hS.comp_strictMono (hκ.comp hη)).regularPartsCompatible' →
    ∀ ε : ℝ≥0∞, 0 < ε → ∃ U ∈ 𝓝 x, ∀ q ∈ U, ∀ zs : ∀ k, (P (some (κ k))).flow.SpaceTime,
      (C.reindex (Option.map κ)).PointConvergesWithin
        (fun o => (extend (P := fun o => P (o.map κ)) q zs o).time)
        (fun o => (extend (P := fun o => P (o.map κ)) q zs o).point) W →
      (∀ᶠ k in atTop, ε < (ρ (κ k)).radius (zs k)) →
      x ∈ smoothSet (C.reindex (Option.map κ)) W (hS.comp_strictMono hκ).ordConnected_times
        (fun o => hIn (o.map κ)) (hS.comp_strictMono hκ).regularPartsCompatible'

/-! ## Two lemmas -/

/-- **`ℛ* ⊆ ℛ` below the top**: the domain clause of Lemma 9.23
(`lemma923_chart_uniform_bounded`). -/
theorem nashRow_smoothSet_subset_regularPart {I : Option ℕ → Set ℝ}
    {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (P o).flow) A} {W : Set ℝ} {H : ℝ≥0}
    (hS : Setting P C W H) (hIn : ∀ o, (P o).times.Nontrivial) {x : (P none).flow.SpaceTime}
    (hxB : ∃ s ∈ (P none).times, (x.time : ℝ) < s)
    (hx : x ∈ smoothSet C W hS.ordConnected_times hIn hS.regularPartsCompatible') :
    x ∈ (P none).flow.regularPart := by
  obtain ⟨s, hs, hxs⟩ := hxB
  exact (lemma923_chart_uniform_bounded hS _ _ _ x hx ⟨s, (P none).subset hs, hxs⟩).1

/-- **A countable set dense in `ℛ`** (l.4815): `ℛ` is second countable. -/
theorem exists_countable_dense_regularPart' {J : Set ℝ} (F : MetricFlow.{u} J)
    (hJ : J.OrdConnected) (hJ2 : J.Nontrivial) :
    ∃ Q : Set F.SpaceTime, Q.Countable ∧ F.regularPart ⊆ closure Q := by
  have : SecondCountableTopology F.regularPart :=
    secondCountableTopology_regularPart_of_ordConnected hJ hJ2
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense F.regularPart
  refine ⟨Subtype.val '' D, hDc.image _, fun x hx => ?_⟩
  exact image_closure_subset_closure_image continuous_subtype_val ⟨⟨x, hx⟩, hDd ⟨x, hx⟩, rfl⟩

/-! ## The assembly -/

/-- **`NashRowRadiusExtensionStatement'` over the two local children**, the port of
`noncollapsedRFLimitTdrrmExtension_of_children`. `Q` is countable and dense in `ℛ`. At a point
`x ∈ ℛ*(κ)` below the top, the modulus child against a nearby `q ∈ Q` below the top gives
`limsup ≤ liminf + ε` for one converging family, and the uniqueness child
(`nashRowRadiusUnique'`) carries the limit to every family. Off `ℛ*(κ)` the limit is `0`:
otherwise a further subsequence `η` has radii `> e`, so `x ∈ ℛ*(κ ∘ η) ⊆ ℛ`
(`nashRowLiminfRadiusSmooth'`); a nearby `q ∈ Q` has hereditary value `> e / 2` (modulus child
along `κ ∘ η`), and the neighbourhood child puts `x ∈ ℛ*(κ)`. -/
theorem nashRowRadiusExtension'_of_children (hmod : NashRowRadiusModulusStatement'.{u} E)
    (hnb : NashRowNeighbourhoodSmoothStatement'.{u} E) :
    NashRowRadiusExtensionStatement'.{u} E := by
  intro I P A C W hS hIn τ₀ Y₀ hτ₀ ρ hTop
  obtain ⟨T, hT⟩ := hTop
  obtain ⟨Q, hQc, hQd⟩ :=
    exists_countable_dense_regularPart' (P none).flow (hS.ordConnected_times none) (hIn none)
  refine ⟨Q, hQc, fun κ hκ hQ => ?_⟩
  have hnear : ∀ x ∈ (P none).flow.regularPart, (∃ s ∈ (P none).times, (x.time : ℝ) < s) →
      ∀ U ∈ 𝓝 x, ∃ q ∈ U, ∃ v : ℝ≥0∞,
        Hered (RadiusConvergesAlong C W fun n => (ρ n).radius) κ q v := by
    intro x hx hxB U hU
    obtain ⟨s, hs, hxs⟩ := hxB
    have hB : {y : (P none).flow.SpaceTime | (y.time : ℝ) < s} ∈ 𝓝 x :=
      (isOpen_lt (continuous_time (P none).flow) continuous_const).mem_nhds hxs
    obtain ⟨q, ⟨hqU, hqs⟩, hqQ⟩ := mem_closure_iff_nhds.mp (hQd hx) _ (inter_mem hU hB)
    exact ⟨q, hqU, hQ q hqQ ⟨s, hs, hqs⟩⟩
  have key : ∀ x : (P none).flow.SpaceTime, (∃ s ∈ (P none).times, (x.time : ℝ) < s) →
      ∃ v : ℝ≥0∞, RadiusConvergesAlong C W (fun n => (ρ n).radius) κ x v := by
    intro x hxB
    have hSκ := hS.comp_strictMono hκ
    by_cases hx : x ∈ smoothSet (C.reindex (Option.map κ)) W hSκ.ordConnected_times
        (fun o => hIn (o.map κ)) hSκ.regularPartsCompatible'
    · -- the limit at a point of `ℛ*(κ)`
      obtain ⟨ys, hys⟩ := nashRow_exists_conv hSκ (fun o => hIn (o.map κ)) x
      have hxR := nashRow_smoothSet_subset_regularPart hSκ (fun o => hIn (o.map κ)) hxB hx
      have hle : limsup (fun k => (ρ (κ k)).radius (ys k)) atTop ≤
          liminf (fun k => (ρ (κ k)).radius (ys k)) atTop := by
        refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
        have hδ : (0 : ℝ≥0∞) < (ε : ℝ≥0∞) / 2 :=
          ENNReal.half_pos (ENNReal.coe_ne_zero.mpr hε.ne')
        obtain ⟨U, hU, hUb⟩ := hmod _ _ W hSκ (fun o => hIn (o.map κ)) τ₀ Y₀ hτ₀
          (fun k => ρ (κ k)) ⟨T, fun k => hT _⟩ x hxB hx ys hys _ hδ
        obtain ⟨q, hqU, v, hv⟩ := hnear x hxR hxB U hU
        obtain ⟨zs, hzs⟩ := nashRow_exists_conv hSκ (fun o => hIn (o.map κ)) q
        have hzt : Tendsto (fun k => (ρ (κ k)).radius (zs k)) atTop (𝓝 v) := hv.self zs hzs
        have hb := hUb q hqU zs hzs
        have h1 : limsup (fun k => (ρ (κ k)).radius (ys k)) atTop ≤ v + (ε : ℝ≥0∞) / 2 := by
          rw [← (hzt.add_const ((ε : ℝ≥0∞) / 2)).limsup_eq]
          exact limsup_le_limsup (hb.mono fun k hk => hk.1)
        have h2 : v ≤ liminf (fun k => (ρ (κ k)).radius (ys k)) atTop + (ε : ℝ≥0∞) / 2 := by
          rw [← hzt.liminf_eq, ← liminf_add_const atTop (fun k => (ρ (κ k)).radius (ys k))
            ((ε : ℝ≥0∞) / 2) (by isBoundedDefault) (by isBoundedDefault)]
          exact liminf_le_liminf (hb.mono fun k hk => hk.2)
        calc limsup (fun k => (ρ (κ k)).radius (ys k)) atTop
            ≤ v + (ε : ℝ≥0∞) / 2 := h1
          _ ≤ liminf (fun k => (ρ (κ k)).radius (ys k)) atTop + (ε : ℝ≥0∞) / 2
              + (ε : ℝ≥0∞) / 2 := by gcongr
          _ = liminf (fun k => (ρ (κ k)).radius (ys k)) atTop + ε := by
              rw [add_assoc, ENNReal.add_halves]
      have ht : Tendsto (fun k => (ρ (κ k)).radius (ys k)) atTop
          (𝓝 (liminf (fun k => (ρ (κ k)).radius (ys k)) atTop)) :=
        tendsto_of_liminf_eq_limsup rfl (le_antisymm hle liminf_le_limsup)
      exact ⟨_, fun ys' hys' => nashRowRadiusUnique' _ _ W hSκ (fun o => hIn (o.map κ)) τ₀ Y₀
        hτ₀ (fun k => ρ (κ k)) ⟨T, fun k => hT _⟩ x hxB hx ys ys' _ hys hys' ht⟩
    · -- the value `0` off `ℛ*(κ)`
      refine ⟨0, fun ys hys => ?_⟩
      by_contra hnt
      rw [ENNReal.tendsto_nhds_zero] at hnt
      push Not at hnt
      obtain ⟨ε, hε, hfr⟩ := hnt
      have hfr' : ∃ᶠ k in atTop, ε < (ρ (κ k)).radius (ys k) := hfr
      obtain ⟨e, -, he, heε⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε
      have hepos : 0 < e := ENNReal.ofReal_pos.mp he
      obtain ⟨η, hη, hηε⟩ := extraction_of_frequently_atTop hfr'
      have hκη : StrictMono (κ ∘ η) := hκ.comp hη
      have hSκη := hS.comp_strictMono hκη
      have hY := pointConvergesWithin_reindex_comp (σ := κ) hη hys
      have hlim : 0 < liminf (fun k => (ρ (κ (η k))).radius (ys (η k))) atTop :=
        hε.trans_le (le_liminf_of_le (by isBoundedDefault)
          (Eventually.of_forall fun k => (hηε k).le))
      have hxη := nashRowLiminfRadiusSmooth' _ _ W hSκη (fun o => hIn (o.map (κ ∘ η))) τ₀ Y₀
        hτ₀ (fun k => ρ ((κ ∘ η) k)) ⟨T, fun k => hT _⟩ x hxB _ hY hlim
      have hxR := nashRow_smoothSet_subset_regularPart hSκη (fun o => hIn (o.map (κ ∘ η))) hxB
        hxη
      have hq4 : (0 : ℝ≥0∞) < ENNReal.ofReal (e / 4) := ENNReal.ofReal_pos.mpr (by linarith)
      have hq2 : (0 : ℝ≥0∞) < ENNReal.ofReal (e / 2) := ENNReal.ofReal_pos.mpr (by linarith)
      obtain ⟨U₁, hU₁, hb₁⟩ := hmod _ _ W hSκη (fun o => hIn (o.map (κ ∘ η))) τ₀ Y₀ hτ₀
        (fun k => ρ ((κ ∘ η) k)) ⟨T, fun k => hT _⟩ x hxB hxη _ hY _ hq4
      obtain ⟨U₂, hU₂, hb₂⟩ := hnb P C W hS hIn τ₀ Y₀ hτ₀ ρ ⟨T, hT⟩ κ η hκ hη x hxB hxη _ hq2
      obtain ⟨q, ⟨hq₁, hq₂⟩, v, hv⟩ := hnear x hxR hxB _ (inter_mem hU₁ hU₂)
      obtain ⟨zs, hzs⟩ := nashRow_exists_conv hSκ (fun o => hIn (o.map κ)) q
      have hzη := pointConvergesWithin_reindex_comp (σ := κ) hη hzs
      have hzt : Tendsto (fun k => (ρ (κ (η k))).radius (zs (η k))) atTop (𝓝 v) :=
        hv η hη _ hzη
      have hge : ENNReal.ofReal e ≤ v + ENNReal.ofReal (e / 4) := by
        refine ge_of_tendsto (hzt.add_const _) ?_
        filter_upwards [hb₁ q hq₁ _ hzη] with k hk
        exact (heε.trans (hηε k)).le.trans hk.1
      have hv2 : ENNReal.ofReal (e / 2) < v := by
        by_contra hcon
        push Not at hcon
        have h3 : v + ENNReal.ofReal (e / 4) ≤ ENNReal.ofReal (e / 2 + e / 4) := by
          rw [ENNReal.ofReal_add (by linarith) (by linarith)]
          gcongr
        have hlt : ENNReal.ofReal (e / 2 + e / 4) < ENNReal.ofReal e :=
          (ENNReal.ofReal_lt_ofReal_iff hepos).mpr (by linarith)
        exact absurd (hge.trans h3) (not_le.mpr hlt)
      exact hx (hb₂ q hq₂ zs hzs ((hv.self zs hzs).eventually (lt_mem_nhds hv2)))
  choose! rad hrad using key
  exact ⟨rad, hrad⟩

/-- **`NashSubseqRadiusStatement'` over the two local children** (`Lem_tdrrm` (a), (b)): the
uniqueness child is proved (`nashRowRadiusUnique'`, via `nashSubseqRadius'_of_extension`). -/
theorem nashSubseqRadius'_of_extensionChildren (hmod : NashRowRadiusModulusStatement'.{u} E)
    (hnb : NashRowNeighbourhoodSmoothStatement'.{u} E) : NashSubseqRadiusStatement'.{u} E :=
  nashSubseqRadius'_of_extension (nashRowRadiusExtension'_of_children hmod hnb)

end RicciFlow.Bamler.Structure
