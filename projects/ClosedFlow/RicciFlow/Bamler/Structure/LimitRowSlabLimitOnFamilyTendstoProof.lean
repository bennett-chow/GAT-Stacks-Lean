/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowSlabLimitOnFamilySplit
import RicciFlow.Bamler.Structure.LimitRowSlabLimitOnCompareSplit
import RicciFlow.Bamler.Structure.Thm1528WindowFamilyExtensionProof

/-! # (Fam-T) the radii along one window family converge, over (Fam-Sp) and (Fam-Nb)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_tdrrm`, l.4834–4860 (the
extension claim), in the setting l.4471–4480 with `I_∞ = (-S, 0]`.

Port of `selbr_window_family_tendsto` (`Thm1528WindowFamilyExtensionProof.lean`) to the windows
`limitRowWindowOn` of a limit over `(-S, 0]`. Every window `(a, 0)`, `-S < a`, of every tail has
its `Setting` (W1, `limitRowSlabLimitOnSetting`), so tail `0` serves along every further
subsequence and no far tail is needed.

## Proved here

* `limitRowWindowOn_leftAcc`, `limitRowWindowOn_image_mem_nhds` — the window limit flow is an
  open piece of `R` (port of `selbr_window_image_mem_nhds`);
* `limitRowWindowOn_exists_dense_family` — a window family through a point of `Q` near a regular
  window point (the `near` step of `selbr_window_family_tendsto`);
* `limitRowSlabLimitOn_radiusModulus` — the radius modulus from (Fam-Sp) (port of
  `selbrWindowModulus_rowRadius`);
* `limitRowSlabLimitOnFamilyTendsto_of_children` — (Fam-T) ⇐ (Fam-Sp) + (Fam-Nb), with the
  proved smoothness step `limitRowSlabLimitOn_mem_smoothSet_of_liminf_pos` and the proved
  reindexing (Cmp-1) `limitRowSlabLimitOnReindex`;
* `limitRowSlabLimitOnFamilyExtension_of_children` — (Fam) ⇐ (Fam-Sp) + (Fam-Nb).

No route through hstar (`NashRowStarCoverStatement'`), `NashTransferCoreStatement'` or its
consumers, `NashRowOriginalRadius*`, `Lem_tdrrm`(g), `Box216BridgeTransport` or `Box*Closure`
lemmas.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry
open scoped NNReal ENNReal

namespace RicciFlow.Bamler.Structure

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The window limit flow inside `R` -/

/-- The window times `(Ioc (-S) 0 ∩ Ioo a 0) ∩ R.times`, `-S ≤ a`, are left-accumulation
times. -/
theorem limitRowWindowOn_leftAcc {S : ℝ} {R : MetricFlowPair.{0} (Ioc (-S) 0)}
    (hR : R.times = Ioc (-S) 0) {a : ℝ} (hSa : -S ≤ a)
    (t : ((Ioc (-S) 0 ∩ Ioo a 0) ∩ R.times : Set ℝ)) :
    IsLeftAccumulationTime ((Ioc (-S) 0 ∩ Ioo a 0) ∩ R.times) t := by
  have hmem : ∀ r : ℝ, -S < r → r ≤ 0 → r ∈ R.times := fun r h1 h2 => by
    rw [hR]; exact ⟨h1, h2⟩
  have hJ : ((Ioc (-S) 0 ∩ Ioo a 0) ∩ R.times).OrdConnected :=
    (ordConnected_Ioc.inter ordConnected_Ioo).inter (by rw [hR]; exact ordConnected_Ioc)
  have h1 : a < (t : ℝ) := t.2.1.2.1
  have h2 : (t : ℝ) < 0 := t.2.1.2.2
  refine isLeftAccumulationTime_of_ordConnected hJ t
    ⟨⟨(a + t) / 2, ⟨⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩,
      hmem _ (by linarith) (by linarith)⟩⟩, ?_⟩
  exact show (a + t) / 2 < (t : ℝ) by linarith

/-- **The window limit flow is an open piece of `R`** (port of `selbr_window_image_mem_nhds`):
the inclusion maps neighbourhoods to neighbourhoods (`restrictSpaceTimeHomeomorph`; the window
times are open in `(-S, 0]`). -/
theorem limitRowWindowOn_image_mem_nhds [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{0} E Y} {φ : ℕ → ℕ} {S : ℝ} {R : MetricFlowPair.{0} (Ioc (-S) 0)}
    (hR : R.times = Ioc (-S) 0) {M : ℕ} {a : ℝ} (hSa : -S ≤ a)
    {x : (limitRowWindowOn Z φ R M a none).flow.SpaceTime}
    {U : Set (limitRowWindowOn Z φ R M a none).flow.SpaceTime} (hU : U ∈ 𝓝 x) :
    (fun w => (R.flow.restrictSpaceTimeEquiv
        (inter_subset_right : (Ioc (-S) 0 ∩ Ioo a 0) ∩ R.times ⊆ R.times) w).val) '' U ∈
      𝓝 (R.flow.restrictSpaceTimeEquiv
        (inter_subset_right : (Ioc (-S) 0 ∩ Ioo a 0) ∩ R.times ⊆ R.times) x).val := by
  let h := R.flow.restrictSpaceTimeHomeomorph
    (inter_subset_right : (Ioc (-S) 0 ∩ Ioo a 0) ∩ R.times ⊆ R.times)
    (limitRowWindowOn_leftAcc hR hSa)
  have hopen : IsOpen
      {p : R.flow.SpaceTime | (p.time : ℝ) ∈ (Ioc (-S) 0 ∩ Ioo a 0) ∩ R.times} := by
    have he : {p : R.flow.SpaceTime | (p.time : ℝ) ∈ (Ioc (-S) 0 ∩ Ioo a 0) ∩ R.times} =
        {p : R.flow.SpaceTime | a < (p.time : ℝ)} ∩ {p | (p.time : ℝ) < 0} := by
      ext p
      exact ⟨fun hp => ⟨hp.1.2.1, hp.1.2.2⟩,
        fun hp => ⟨⟨R.subset p.time.2, hp.1, hp.2⟩, p.time.2⟩⟩
    rw [he]
    have hc : Continuous fun p : R.flow.SpaceTime => (p.time : ℝ) :=
      R.flow.continuous_time
    exact (isOpen_lt continuous_const hc).inter (isOpen_lt hc continuous_const)
  have h1 : h '' U ∈ 𝓝 (h x) := h.isOpenMap.image_mem_nhds hU
  have h2 := hopen.isOpenMap_subtype_val.image_mem_nhds h1
  refine mem_of_superset h2 ?_
  rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
  exact ⟨w, hw, rfl⟩

/-- **A window family through a point of `Q` near a regular window point** (the `near` step of
`selbr_window_family_tendsto`). If `Q` is dense in `ℛ(R)` and `x` is a regular point of the
window `(a, 0)`, `-S < a`, of tail `0` along `κ`, then every neighbourhood `U` of `x` contains
the window point of some `q ∈ Q`, and some window family converges to it. -/
theorem limitRowWindowOn_exists_dense_family [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{0} E Y} {S : ℝ} (hS : ∀ k, S < (Z k).tolerance⁻¹) {φ : ℕ → ℕ}
    {R : MetricFlowPair.{0} (Ioc (-S) 0)}
    {C : MetricFlow.Correspondence.{0, 0} (fun o => (limitRowFamilyOn Z φ R o).flow)
      (Ioc (-S) 0)} (hZ : IsLimitRowSlabLimitOn Z φ (Ioc (-S) 0) R C) {κ : ℕ → ℕ}
    (hκ : StrictMono κ) {Q : Set R.flow.SpaceTime} (hQd : R.flow.regularPart ⊆ closure Q)
    {a : ℝ} (hSa : -S < a) {x : (limitRowWindowOn Z (φ ∘ κ) R 0 a none).flow.SpaceTime}
    (hx : x ∈ (limitRowWindowOn Z (φ ∘ κ) R 0 a none).flow.regularPart)
    {U : Set (limitRowWindowOn Z (φ ∘ κ) R 0 a none).flow.SpaceTime} (hU : U ∈ 𝓝 x) :
    ∃ q ∈ Q, ∃ (hsw : (q.time : ℝ) ∈ Ioo a 0)
      (Xq : ∀ o, (limitRowWindowOn Z (φ ∘ κ) R 0 a o).flow.SpaceTime),
      Xq none = limitRowWindowPointOn Z (φ ∘ κ) R 0 a q.time.2 hsw q.point ∧ Xq none ∈ U ∧
      (limitRowWindowCorrespondenceOn Z (φ ∘ κ) R
          (limitRowSubseqCorrespondenceOn Z φ R C κ) 0 a).PointConvergesWithin
          (fun o => (Xq o).time) (fun o => (Xq o).point) (∅ ∩ Ioo a 0) := by
  have hR : R.times = Ioc (-S) 0 := hZ.2.1
  obtain ⟨hlt, hSet⟩ := limitRowSlabLimitOnSetting (E := E) Z S hS (φ ∘ κ) R _
    (isLimitRowSlabLimitOn_subseq hZ hκ) a hSa.le 0
  have hV := limitRowWindowOn_image_mem_nhds hR hSa.le hU
  have hxR := limitRowWindowPointOn_mem_regularPart_of_window Z (φ ∘ κ) R hR 0 hSa.le
    x.time.2.2 x.time.2.1.2 x.point hx
  obtain ⟨q, hqV, hqQ⟩ := mem_closure_iff_nhds.mp (hQd hxR) _ hV
  obtain ⟨w, hwU, rfl⟩ := hqV
  have hsw : (w.time : ℝ) ∈ Ioo a 0 := w.time.2.1.2
  have hne : ∀ k, ((limitRowWindowOn Z (φ ∘ κ) R 0 a (some k)).times).Nonempty :=
    fun k => ⟨w.time, hSet.fullyDefined (some k)
      ⟨⟨((hlt k).trans hsw.1).le, hsw.2.le⟩, hsw⟩⟩
  obtain ⟨Xq, hXq, hcq, -⟩ := hSet.converges.exists_pointConvergesWithin_of_full_times
    (hSet.ordConnected none) (fun k => hSet.fullyDefined (some k)) hne hSet.hConcentrated w
  exact ⟨_, hqQ, hsw, Xq, hXq, hXq ▸ hwU, hcq⟩

/-! ## The radius modulus from (Fam-Sp) -/

/-- **The radius modulus at a point of `ℛ*` on a window, from (Fam-Sp)** (port of
`selbrWindowModulus_rowRadius`; l.4836–4846): `r_Rm` is `1`-Lipschitz in space with
`|∂_t r_Rm²| ≤ 2 (n² + 1)` (`selbrRowRadius_le_of_close`), and nearby limit points have nearby
times. -/
theorem limitRowSlabLimitOn_radiusModulus [NeZero (Module.finrank ℝ E)]
    (hsp : LimitRowSlabLimitOnWindowSpatialModulusStatement E) {Y : ℝ}
    {Z : ℕ → LimitRow.{0} E Y} {S : ℝ} (hS : ∀ k, S < (Z k).tolerance⁻¹) {φ : ℕ → ℕ}
    {R : MetricFlowPair.{0} (Ioc (-S) 0)}
    {C : MetricFlow.Correspondence.{0, 0} (fun o => (limitRowFamilyOn Z φ R o).flow)
      (Ioc (-S) 0)} (hZ : IsLimitRowSlabLimitOn Z φ (Ioc (-S) 0) R C) {κ : ℕ → ℕ}
    (hκ : StrictMono κ) {a : ℝ} (hSa : -S < a) (ha : a < 0)
    (hlt : ∀ k, (Z ((φ ∘ κ) (k + 0))).shiftStart < a)
    (hSet : Setting (limitRowWindowOn Z (φ ∘ κ) R 0 a)
      (limitRowWindowCorrespondenceOn Z (φ ∘ κ) R
        (limitRowSubseqCorrespondenceOn Z φ R C κ) 0 a)
      (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)))
    (X : ∀ o, (limitRowWindowOn Z (φ ∘ κ) R 0 a o).flow.SpaceTime)
    (hconv : (limitRowWindowCorrespondenceOn Z (φ ∘ κ) R
        (limitRowSubseqCorrespondenceOn Z φ R C κ) 0 a).PointConvergesWithin
        (fun o => (X o).time) (fun o => (X o).point) (∅ ∩ Ioo a 0))
    (hx : X none ∈ smoothSet (limitRowWindowCorrespondenceOn Z (φ ∘ κ) R
        (limitRowSubseqCorrespondenceOn Z φ R C κ) 0 a) (∅ ∩ Ioo a 0)
      hSet.ordConnected_times (limitRowWindowOn_nontrivial hSa ha hlt hSet)
      hSet.regularPartsCompatible')
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ U ∈ 𝓝 (X none), ∀ X' : ∀ o, (limitRowWindowOn Z (φ ∘ κ) R 0 a o).flow.SpaceTime,
      X' none ∈ U →
      (limitRowWindowCorrespondenceOn Z (φ ∘ κ) R
          (limitRowSubseqCorrespondenceOn Z φ R C κ) 0 a).PointConvergesWithin
          (fun o => (X' o).time) (fun o => (X' o).point) (∅ ∩ Ioo a 0) →
      ∀ᶠ k in atTop,
        selbrRowRadius Z ((φ ∘ κ) (k + 0)) (X (some k)).point.val ((X (some k)).time : ℝ) ≤
            selbrRowRadius Z ((φ ∘ κ) (k + 0)) (X' (some k)).point.val
              ((X' (some k)).time : ℝ) + ε ∧
          selbrRowRadius Z ((φ ∘ κ) (k + 0)) (X' (some k)).point.val
              ((X' (some k)).time : ℝ) ≤
            selbrRowRadius Z ((φ ∘ κ) (k + 0)) (X (some k)).point.val
              ((X (some k)).time : ℝ) + ε := by
  by_cases htop : ε = ⊤
  · exact ⟨univ, univ_mem, fun X' _ _ => Eventually.of_forall fun k => by simp [htop]⟩
  set e := ε.toReal with he_def
  have hepos : 0 < e := ENNReal.toReal_pos hε.ne' htop
  have hεe : ε = ENNReal.ofReal e := (ENNReal.ofReal_toReal htop).symm
  set Cn : ℝ := 2 * ((Module.finrank ℝ E : ℝ) ^ 2 + 1) with hCn
  have hCpos : 0 < Cn := by positivity
  set δ : ℝ := min (e / 2) ((e / 2) ^ 2 / Cn) with hδ_def
  have hδ : 0 < δ := lt_min (half_pos hepos) (by positivity)
  obtain ⟨U, hU, hUb⟩ := hsp Z S hS φ R C hZ κ hκ a hSa ha hlt hSet X hconv hx δ hδ
  have hct : Continuous fun w : (limitRowWindowOn Z (φ ∘ κ) R 0 a none).flow.SpaceTime =>
      |(w.time : ℝ) - (X none).time| :=
    continuous_abs.comp
      ((limitRowWindowOn Z (φ ∘ κ) R 0 a none).flow.continuous_time.sub continuous_const)
  have hUt : {w : (limitRowWindowOn Z (φ ∘ κ) R 0 a none).flow.SpaceTime |
      |(w.time : ℝ) - (X none).time| < δ} ∈ 𝓝 (X none) :=
    (isOpen_lt hct continuous_const).mem_nhds
      (by change |((X none).time : ℝ) - (X none).time| < δ; rw [sub_self, abs_zero]; exact hδ)
  refine ⟨U ∩ _, inter_mem hU hUt, fun X' hX' hc' => ?_⟩
  have hgap : Tendsto (fun k => |((X' (some k)).time : ℝ) - (X (some k)).time|) atTop
      (𝓝 |((X' none).time : ℝ) - (X none).time|) := (hc'.1.sub hconv.1).abs
  have hmem : ∀ (W : ∀ o, (limitRowWindowOn Z (φ ∘ κ) R 0 a o).flow.SpaceTime) (k : ℕ),
      ((W (some k)).time : ℝ) ∈ Icc (Z ((φ ∘ κ) (k + 0))).shiftStart 0 := fun W k =>
    ((limitRowWindowOn Z (φ ∘ κ) R 0 a (some k)).subset (W (some k)).time.2).1
  filter_upwards [hUb X' hX'.1 hc', hgap.eventually (gt_mem_nhds hX'.2)] with k hk hkt
  have hd : riemannianEDistOf ((Z ((φ ∘ κ) (k + 0))).S.base.metric
      ((Z ((φ ∘ κ) (k + 0))).T + (X (some k)).time)) (X (some k)).point.val
      (X' (some k)).point.val < ENNReal.ofReal (e / 2) :=
    hk.trans_le (ENNReal.ofReal_le_ofReal (min_le_left _ _))
  have ht : Cn * |((X' (some k)).time : ℝ) - (X (some k)).time| ≤ (e / 2) ^ 2 := by
    have h1 : |((X' (some k)).time : ℝ) - (X (some k)).time| ≤ (e / 2) ^ 2 / Cn :=
      hkt.le.trans (min_le_right _ _)
    rwa [le_div_iff₀ hCpos, mul_comm] at h1
  rw [hεe]
  exact selbrRowRadius_le_of_close Z _ _ _ (hmem X k) (hmem X' k) hepos hd ht

/-! ## The glue -/

/-- **(Fam-T) over (Fam-Sp) and (Fam-Nb)** (port of `selbr_window_family_tendsto`). Write `r`
for the row radii along the window family `X`. If its limit is in `ℛ*` of the window, the
radius modulus (from (Fam-Sp)) against the window family of a nearby `q ∈ Q`, whose radii
converge (hereditary value of `q`, read on the same window), gives `limsup r ≤ liminf r + ε`.
Otherwise `r → 0`: else along some `η` the radii stay `> e`; the family read along `κ ∘ η`
(`limitRowSlabLimitOnReindex`, tail `0` has its `Setting` by W1) has its limit in `ℛ*` of the
`κ ∘ η` window (`limitRowSlabLimitOn_mem_smoothSet_of_liminf_pos`), so in `ℛ`; a nearby
`q ∈ Q` has hereditary value `> e / 2` (the modulus along `κ ∘ η`), and (Fam-Nb) along `κ`
puts the limit in `ℛ*`, a contradiction. -/
theorem limitRowSlabLimitOnFamilyTendsto_of_children
    (hsp : LimitRowSlabLimitOnWindowSpatialModulusStatement E)
    (hnb : LimitRowSlabLimitOnWindowNeighbourhoodStatement E) :
    LimitRowSlabLimitOnFamilyTendstoStatement E := by
  intro _ Y Z S hS φ R C hZ Q hQd κ hκ hQ a hSa X hconv
  have ha : a < 0 := (X none).time.2.1.2.1.trans (X none).time.2.1.2.2
  obtain ⟨hlt, hSet⟩ := limitRowSlabLimitOnSetting (E := E) Z S hS (φ ∘ κ) R _
    (isLimitRowSlabLimitOn_subseq hZ hκ) a hSa.le 0
  change ∃ v : ℝ≥0∞, Tendsto (fun j => selbrRowRadius Z ((φ ∘ κ) (j + 0))
    (X (some j)).point.val ((X (some j)).time : ℝ)) atTop (𝓝 v)
  by_cases hx : X none ∈ smoothSet (limitRowWindowCorrespondenceOn Z (φ ∘ κ) R
      (limitRowSubseqCorrespondenceOn Z φ R C κ) 0 a) (∅ ∩ Ioo a 0)
      hSet.ordConnected_times (limitRowWindowOn_nontrivial hSa ha hlt hSet)
      hSet.regularPartsCompatible'
  · -- the limit at a point of `ℛ*`
    have hreg := (lemma923_chart_uniform_bounded hSet hSet.ordConnected_times
      (limitRowWindowOn_nontrivial hSa ha hlt hSet) hSet.regularPartsCompatible' (X none) hx
      (limitRowWindowOn_htop (X none))).1
    refine ennreal_tendsto_of_forall_close fun ε hε => ?_
    obtain ⟨U, hU, hUb⟩ :=
      limitRowSlabLimitOn_radiusModulus hsp hS hZ hκ hSa ha hlt hSet X hconv hx hε
    obtain ⟨q, hqQ, hsw, Xq, hXq, hXqU, hcq⟩ :=
      limitRowWindowOn_exists_dense_family hS hZ hκ hQd hSa hreg hU
    obtain ⟨v, hv⟩ := hQ q hqQ
    exact ⟨_, v, hv.self a 0 hSa hSet hsw Xq hXq hcq, hUb Xq hXqU hcq⟩
  · -- the value `0` off `ℛ*`
    refine ⟨0, ?_⟩
    by_contra hnt
    rw [ENNReal.tendsto_nhds_zero] at hnt
    push Not at hnt
    obtain ⟨ε, hε, hfr⟩ := hnt
    have hfr' : ∃ᶠ k in atTop, ε < selbrRowRadius Z ((φ ∘ κ) (k + 0))
        (X (some k)).point.val ((X (some k)).time : ℝ) := hfr
    obtain ⟨e, -, he, heε⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε
    have hepos : 0 < e := ENNReal.ofReal_pos.mp he
    obtain ⟨η, hη, hηε⟩ := extraction_of_frequently_atTop hfr'
    have hκ₂ : StrictMono (κ ∘ η) := hκ.comp hη
    obtain ⟨hlt₁, hSet₁⟩ := limitRowSlabLimitOnSetting (E := E) Z S hS (φ ∘ (κ ∘ η)) R _
      (isLimitRowSlabLimitOn_subseq hZ hκ₂) a hSa.le 0
    obtain ⟨X₁, hX₁, hc₁, hr₁⟩ := limitRowSlabLimitOnReindex Z φ R C (selbrRowRadius Z) κ
      (κ ∘ η) 0 0 a η hη (fun _ => rfl) X hconv
    have hgt₁ : ∀ k, ENNReal.ofReal e < selbrRowRadius Z (φ ((κ ∘ η) (k + 0)))
        (X₁ (some k)).point.val ((X₁ (some k)).time : ℝ) := fun k =>
      lt_of_lt_of_eq (heε.trans (hηε k)) (hr₁ k).symm
    have hx₁ := limitRowSlabLimitOn_mem_smoothSet_of_liminf_pos hS hZ hκ₂ hSa ha hlt₁ hSet₁
      X₁ hc₁ (he.trans_le (le_liminf_of_le (by isBoundedDefault)
        (Eventually.of_forall fun k => (hgt₁ k).le)))
    have hreg₁ := (lemma923_chart_uniform_bounded hSet₁ hSet₁.ordConnected_times
      (limitRowWindowOn_nontrivial hSa ha hlt₁ hSet₁) hSet₁.regularPartsCompatible' (X₁ none)
      hx₁ (limitRowWindowOn_htop (X₁ none))).1
    have hreg : X none ∈ (limitRowWindowOn Z (φ ∘ κ) R 0 a none).flow.regularPart := by
      rw [← hX₁]
      exact hreg₁
    have hq4 : (0 : ℝ≥0∞) < ENNReal.ofReal (e / 4) := ENNReal.ofReal_pos.mpr (by linarith)
    have hq2 : (0 : ℝ≥0∞) < ENNReal.ofReal (e / 2) := ENNReal.ofReal_pos.mpr (by linarith)
    obtain ⟨U₁, hU₁, hb₁⟩ :=
      limitRowSlabLimitOn_radiusModulus hsp hS hZ hκ₂ hSa ha hlt₁ hSet₁ X₁ hc₁ hx₁ hq4
    obtain ⟨U₂, hU₂, hb₂⟩ := hnb Z S hS φ R C hZ κ hκ a hSa ha hlt hSet (X none) hreg _ hq2
    have hU₁' : U₁ ∈ 𝓝 (X none) := by
      rw [← hX₁]
      exact hU₁
    obtain ⟨q, hqQ, hsw, Xq, hXq, ⟨hq₁, hq₂⟩, hcq⟩ :=
      limitRowWindowOn_exists_dense_family hS hZ hκ hQd hSa hreg (inter_mem hU₁' hU₂)
    obtain ⟨Xq₁, hXq₁, hcq₁, -⟩ := limitRowSlabLimitOnReindex Z φ R C (selbrRowRadius Z) κ
      (κ ∘ η) 0 0 a η hη (fun _ => rfl) Xq hcq
    obtain ⟨v, hv⟩ := hQ q hqQ
    have hzt : Tendsto (fun k => selbrRowRadius Z (φ ((κ ∘ η) (k + 0)))
        (Xq₁ (some k)).point.val ((Xq₁ (some k)).time : ℝ)) atTop (𝓝 v) :=
      hv η hη a 0 hSa hSet₁ hsw Xq₁ (by rw [hXq₁]; exact hXq) hcq₁
    have hge : ENNReal.ofReal e ≤ v + ENNReal.ofReal (e / 4) := by
      refine ge_of_tendsto (hzt.add_const _) ?_
      filter_upwards [hb₁ Xq₁ (by rw [hXq₁]; exact hq₁) hcq₁] with k hk
      exact (hgt₁ k).le.trans hk.1
    have hv2 : ENNReal.ofReal (e / 2) < v := by
      by_contra hcon
      push Not at hcon
      have h3 : v + ENNReal.ofReal (e / 4) ≤ ENNReal.ofReal (e / 2 + e / 4) := by
        rw [ENNReal.ofReal_add (by linarith) (by linarith)]
        gcongr
      have hlt' : ENNReal.ofReal (e / 2 + e / 4) < ENNReal.ofReal e :=
        (ENNReal.ofReal_lt_ofReal_iff hepos).mpr (by linarith)
      exact absurd (hge.trans h3) (not_le.mpr hlt')
    have hconvq : Tendsto (fun k => selbrRowRadius Z ((φ ∘ κ) (k + 0))
        (Xq (some k)).point.val ((Xq (some k)).time : ℝ)) atTop (𝓝 v) :=
      hv.self a 0 hSa hSet hsw Xq hXq hcq
    exact hx (hb₂ Xq hq₂ hcq (hconvq.eventually (lt_mem_nhds hv2)))

/-- **(Fam) over (Fam-Sp) and (Fam-Nb)**: `limitRowSlabLimitOnFamilyExtension_of_tendsto` with
the glue above. -/
theorem limitRowSlabLimitOnFamilyExtension_of_children
    (hsp : LimitRowSlabLimitOnWindowSpatialModulusStatement E)
    (hnb : LimitRowSlabLimitOnWindowNeighbourhoodStatement E) :
    LimitRowSlabLimitOnFamilyExtensionStatement E :=
  limitRowSlabLimitOnFamilyExtension_of_tendsto
    (limitRowSlabLimitOnFamilyTendsto_of_children hsp hnb)

end RicciFlow.Bamler.Structure
