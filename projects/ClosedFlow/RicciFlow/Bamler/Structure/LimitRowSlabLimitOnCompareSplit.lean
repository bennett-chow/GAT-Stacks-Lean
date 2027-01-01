/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowSlabLimitOnRadiusSingularProof
import RicciFlow.Bamler.Structure.Thm1528WindowStarCompareProof

/-! # (Cmp) the window comparison on a limit over `(-S, 0]`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: `Cl_rrm_conv_pt` (a),(b)
(l.4794–4810) and `Cl_rrm_RRstar_conv` (a),(b) (l.4777–4791), in the setting l.4471–4480 with
`I_∞ = (-S, 0]`.

The child (Cmp) `LimitRowSlabLimitOnCompareStatement` of
`LimitRowSlabLimitOnSelectionSplit.lean` is proved here (`limitRowSlabLimitOnCompare`), by
porting the full-slab route (`selbr_window_reindex`, `selbrCompare_of_starCompare`,
`selbr_window_shrink`, `selbr_window_compare_of_smooth_gen`, `selbr_windowConv_of_ne_zero`;
`Thm1528WindowSelectionProof.lean`, `Thm1528WindowStarCompareProof.lean`). The full-slab
`thm1528WindowStarCompare` cannot be instantiated (its `R` lives over `Iic 0` and its tails need
`tolerance → 0`); on a limit over `(-S, 0]` every tail and window `-S < a` has its `Setting` by
W1 (`limitRowSlabLimitOnSetting`).

* (Cmp-1) `LimitRowSlabLimitOnReindexStatement` — reindexing a window family. **Proved**
  (`limitRowSlabLimitOnReindex`).
* (Cmp-2) `LimitRowSlabLimitOnFamilyCompareStatement` — one window family with radii tending
  to `v` gives the window clause `LimitRowWindowConvOn` at `z` with value `v`. **Proved**
  (`limitRowSlabLimitOnFamilyCompare`); also over (Cmp-3)
  (`limitRowSlabLimitOnFamilyCompare_of_starCompare`).
* (Cmp-3) `LimitRowSlabLimitOnStarCompareStatement` — the same at a limit in `ℛ*`. **Proved**
  (`limitRowSlabLimitOnStarCompare`).

Supporting ports: `limitRowSlabLimitOn_mem_smoothSet_of_tendsto` (a nonzero radius limit puts the
limit in `ℛ*`, from the proved (Real) `limitRowWindowChartRealizationOn`),
`limitRowOn_window_shrink`, `limitRowOn_window_compare_of_smooth` (the comparison on one window
at a point of `ℛ*`), `limitRowSlabLimitOn_windowConv_of_ne_zero`.

## Headlines

* `limitRowSlabLimitOnCompare : LimitRowSlabLimitOnCompareStatement E`;
* `limitRowSlabLimitOnCompare_of_familyCompare`, `limitRowSlabLimitOnCompare_of_starCompare`.

No route through hstar (`NashRowStarCoverStatement'`), `NashTransferCoreStatement'` or its
consumers, `NashRowOriginalRadius*`, `Lem_tdrrm`(g), `Box216BridgeTransport` or `Box*Closure`
lemmas.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence DifferentialGeometry.PDE.RicciFlow
open scoped NNReal ENNReal

namespace RicciFlow.Bamler.Structure

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## (Cmp-1) reindexing, proved -/

variable (E) in
/-- **Child (Cmp-1): reindexing a window family over a time set `A`** (sibling of
`selbr_window_reindex`). If `κ' (k + M') = κ (g k + M)` with `g` strictly increasing, a window
family `X` of `(κ, M)` on `(a, 0)` read along `g` is a window family of `(κ', M')` on `(a, 0)`
with the same limit point, converging within the window correspondence, and with the same row
values `ρr`.
*Why true:* the `some k` entries are `X (some (g k))` cast along `κ' (k + M') = κ (g k + M)`;
convergence is the transport `thm1528_window_transport` / `limitRowOn_window_transport_symm`.
*Size:* ~60. -/
def LimitRowSlabLimitOnReindexStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)] {Y : ℝ} (Z : ℕ → LimitRow.{0} E Y) (φ : ℕ → ℕ) {A : Set ℝ}
    (R : MetricFlowPair.{0} A)
    (C : MetricFlow.Correspondence.{0, 0} (fun o => (limitRowFamilyOn Z φ R o).flow) A)
    (ρr : ∀ i : ℕ, (Z i).M → ℝ → ℝ≥0∞) (κ κ' : ℕ → ℕ) (M M' : ℕ) (a : ℝ) (g : ℕ → ℕ),
    StrictMono g → (∀ k, κ' (k + M') = κ (g k + M)) →
    ∀ X : ∀ o, (limitRowWindowOn Z (φ ∘ κ) R M a o).flow.SpaceTime,
    (limitRowWindowCorrespondenceOn Z (φ ∘ κ) R (limitRowSubseqCorrespondenceOn Z φ R C κ)
      M a).PointConvergesWithin (fun o => (X o).time) (fun o => (X o).point) (∅ ∩ Ioo a 0) →
    ∃ X' : ∀ o, (limitRowWindowOn Z (φ ∘ κ') R M' a o).flow.SpaceTime,
      X' none = X none ∧
      (limitRowWindowCorrespondenceOn Z (φ ∘ κ') R (limitRowSubseqCorrespondenceOn Z φ R C κ')
        M' a).PointConvergesWithin (fun o => (X' o).time) (fun o => (X' o).point)
          (∅ ∩ Ioo a 0) ∧
      ∀ k, ρr (φ (κ' (k + M'))) (X' (some k)).point.val ((X' (some k)).time : ℝ) =
        ρr (φ (κ (g k + M))) (X (some (g k))).point.val ((X (some (g k))).time : ℝ)

/-- **(Cmp-1) proved** (port of `selbr_window_reindex` to limits over a time set `A`). -/
theorem limitRowSlabLimitOnReindex : LimitRowSlabLimitOnReindexStatement E := by
  intro _ Y Z φ A R C ρr κ κ' M M' a g hg hidx X hconv
  let Q : ℕ → Type := fun i =>
    (((Z i).slabPair).restrict
      (inter_subset_left : Icc (Z i).shiftStart 0 ∩ Ioo a 0 ⊆ _)).flow.SpaceTime
  let X' : ∀ o, (limitRowWindowOn Z (φ ∘ κ') R M' a o).flow.SpaceTime :=
    fun o => match o with
    | none => X none
    | some k => cast (congrArg (fun j => Q (φ j)) (hidx k).symm) (X (some (g k)))
  let G : Option ℕ → Option ℕ := fun o =>
    Option.map κ (Option.map (· + M) (Option.map g o))
  let Xb : ∀ o, ((limitRowFamilyOn Z φ R (G o)).restrict
      (inter_subset_left : _ ∩ Ioo a 0 ⊆ _)).flow.SpaceTime := fun o =>
    match o with
    | none => X none
    | some k => X (some (g k))
  have h1 := hconv.comp_strictMono hg
  have hXb : HEq (fun o : Option ℕ => X (o.map g)) Xb := by
    refine Function.hfunext rfl fun o o' h => ?_
    obtain rfl := eq_of_heq h
    cases o <;> rfl
  have h2 := thm1528_window_transport (W := Ioo a 0) (J := ∅ ∩ Ioo a 0) C (Option.map κ)
    (fun o => Option.map (· + M) (Option.map g o)) G rfl
    (limitRowSubseqOn_domains_eq Z φ κ A) (limitRowSubseqOn_family_heq Z φ κ R)
    (limitRowSubseqCorrespondenceOn_heq Z φ R C κ) hXb h1
  have hG : (fun o => Option.map κ' (Option.map (· + M') o)) = G := by
    funext o
    cases o with
    | none => rfl
    | some k => exact congrArg some (hidx k)
  have hX' : HEq X' Xb := by
    refine Function.hfunext rfl fun o o' h => ?_
    obtain rfl := eq_of_heq h
    cases o with
    | none => rfl
    | some k => exact cast_heq _ _
  have h3 := limitRowOn_window_transport_symm (W := Ioo a 0) (J := ∅ ∩ Ioo a 0) C
    (Option.map κ') (Option.map (· + M')) G hG
    (limitRowSubseqOn_domains_eq Z φ κ' A) (limitRowSubseqOn_family_heq Z φ κ' R)
    (limitRowSubseqCorrespondenceOn_heq Z φ R C κ') hX' h2
  have hcast : ∀ (j j' : ℕ) (e : j' = j) (x : Q (φ j')),
      ρr (φ j) (cast (congrArg (fun j => Q (φ j)) e) x).point.val
          ((cast (congrArg (fun j => Q (φ j)) e) x).time : ℝ) =
        ρr (φ j') x.point.val (x.time : ℝ) := by
    rintro j j' rfl x
    rfl
  exact ⟨X', rfl, h3, fun k => hcast _ _ (hidx k).symm (X (some (g k)))⟩

/-! ## (Cmp-2) and (Cmp-3) -/

variable (E) in
/-- **Child (Cmp-2): one window family gives the window clause** (Claim 15.17(a),(b) across
windows along one subsequence; sibling of `SelbrCompare`). Along a strict subsequence `κ`, if one
family converging to `z` within a window `(a, 0)`, `-S < a`, of a tail `M` has row curvature
scales tending to `v`, then the window clause `LimitRowWindowConvOn` holds at `z` with value `v`
along `κ`.
In TeX: $x_i \to z$ within $(a, 0)$, $r_{\mathrm{Rm}}(x_i) \to v$ and $x'_i \to z$ within
$(a', 0)$ give $r_{\mathrm{Rm}}(x'_i) \to v$.
*Source:* `Cl_rrm_conv_pt` (a),(b), l.4794–4810; `Cl_rrm_RRstar_conv`, l.4777–4791.
*Why true:* proved below (`limitRowSlabLimitOnFamilyCompare`). -/
def LimitRowSlabLimitOnFamilyCompareStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)] {Y : ℝ} (Z : ℕ → LimitRow.{0} E Y) (S : ℝ),
    (∀ k, S < (Z k).tolerance⁻¹) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{0} (Ioc (-S) 0))
      (C : MetricFlow.Correspondence.{0, 0} (fun o => (limitRowFamilyOn Z φ R o).flow)
        (Ioc (-S) 0)),
    IsLimitRowSlabLimitOn Z φ (Ioc (-S) 0) R C →
    ∀ κ : ℕ → ℕ, StrictMono κ → ∀ (z : R.flow.SpaceTime) (a : ℝ) (M : ℕ), -S < a →
    ∀ (hsw : (z.time : ℝ) ∈ Ioo a 0)
      (X : ∀ o, (limitRowWindowOn Z (φ ∘ κ) R M a o).flow.SpaceTime),
      X none = limitRowWindowPointOn Z (φ ∘ κ) R M a z.time.2 hsw z.point →
      (limitRowWindowCorrespondenceOn Z (φ ∘ κ) R (limitRowSubseqCorrespondenceOn Z φ R C κ)
          M a).PointConvergesWithin (fun o => (X o).time) (fun o => (X o).point)
          (∅ ∩ Ioo a 0) →
    ∀ v : ℝ≥0∞,
      Tendsto (fun k => curvatureRadius (Z (φ (κ (k + M)))).S
        (limitRowWindowRowPointOn Z (φ ∘ κ) R M a k (X (some k)))
        ((Z (φ (κ (k + M)))).T + (X (some k)).time)) atTop (𝓝 v) →
      LimitRowWindowConvOn Z φ S R C κ z v

variable (E) in
/-- **Child (Cmp-3): the window comparison at a point of `ℛ*`** (`Cl_rrm_RRstar_conv` (b)
across windows; sibling of `SelbrStarCompare` / `Thm1528WindowStarCompareStatement`). As
(Cmp-2), with the window `Setting` of the first family and its limit in the smooth-convergence
set `ℛ*` of its window.
In TeX: $z \in \mathcal R^*$, $x_i \to z$ with $r_{\mathrm{Rm}}(x_i) \to v$ and $x'_i \to z$
give $r_{\mathrm{Rm}}(x'_i) \to v$.
*Source:* l.4778–4791.
*Why true:* the proof of `thm1528WindowStarCompare` (`Thm1528WindowStarCompareProof.lean:626`,
`selbrCompare_of_children`) on the windows over `(-S, 0]`: read both families on a common tail
(Cmp-1) and on the common window `(max a a', 0)` (port of `selbr_window_shrink`; W1 gives every
`Setting`); a nonzero limit puts the limit in `ℛ*` ((Real), proved); at a point of `ℛ*` the
uniform charts of Lemma 9.23 (`lemma923_chart_uniform_bounded`) and the fixed worldlines of
window-row charts (`LimitRow.windowRegularChart_worldline`, row-only) give row distance → 0
(`tendsto_edist_of_worldline`), and `r_Rm` is `1`-Lipschitz with `|∂_t r_Rm²| ≤ C(n)`
(`curvatureRadius_liminf_limsup_eq_of_tendsto`), as in `selbr_window_compare_of_smooth_gen`
with `limitRowWindowOn_htop` / `limitRowWindowOn_nontrivial`.
Proved below (`limitRowSlabLimitOnStarCompare`). -/
def LimitRowSlabLimitOnStarCompareStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)] {Y : ℝ} (Z : ℕ → LimitRow.{0} E Y) (S : ℝ),
    (∀ k, S < (Z k).tolerance⁻¹) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{0} (Ioc (-S) 0))
      (C : MetricFlow.Correspondence.{0, 0} (fun o => (limitRowFamilyOn Z φ R o).flow)
        (Ioc (-S) 0)),
    IsLimitRowSlabLimitOn Z φ (Ioc (-S) 0) R C →
    ∀ κ : ℕ → ℕ, StrictMono κ → ∀ (z : R.flow.SpaceTime) (a : ℝ) (M : ℕ) (hSa : -S < a)
      (ha : a < 0) (hlt : ∀ k, (Z ((φ ∘ κ) (k + M))).shiftStart < a)
      (hSet : Setting (limitRowWindowOn Z (φ ∘ κ) R M a)
        (limitRowWindowCorrespondenceOn Z (φ ∘ κ) R (limitRowSubseqCorrespondenceOn Z φ R C κ)
          M a) (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)))
      (hsw : (z.time : ℝ) ∈ Ioo a 0)
      (X : ∀ o, (limitRowWindowOn Z (φ ∘ κ) R M a o).flow.SpaceTime),
      X none = limitRowWindowPointOn Z (φ ∘ κ) R M a z.time.2 hsw z.point →
      (limitRowWindowCorrespondenceOn Z (φ ∘ κ) R (limitRowSubseqCorrespondenceOn Z φ R C κ)
          M a).PointConvergesWithin (fun o => (X o).time) (fun o => (X o).point)
          (∅ ∩ Ioo a 0) →
      X none ∈ smoothSet
        (limitRowWindowCorrespondenceOn Z (φ ∘ κ) R (limitRowSubseqCorrespondenceOn Z φ R C κ)
          M a) (∅ ∩ Ioo a 0) hSet.ordConnected_times
        (limitRowWindowOn_nontrivial hSa ha hlt hSet) hSet.regularPartsCompatible' →
    ∀ v : ℝ≥0∞,
      Tendsto (fun k => curvatureRadius (Z (φ (κ (k + M)))).S
        (limitRowWindowRowPointOn Z (φ ∘ κ) R M a k (X (some k)))
        ((Z (φ (κ (k + M)))).T + (X (some k)).time)) atTop (𝓝 v) →
      LimitRowWindowConvOn Z φ S R C κ z v

/-- **A positive radius limit puts the limit in `ℛ*`** on a window over `(-S, 0]`
(`Cl_rrm_RRstar_conv` (a), from the proved (Real) `limitRowWindowChartRealizationOn` and
`isSmoothAt_of_eventually_chart_bounds`). -/
theorem limitRowSlabLimitOn_mem_smoothSet_of_tendsto [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{0} E Y} {S : ℝ} (hS : ∀ k, S < (Z k).tolerance⁻¹) {φ : ℕ → ℕ}
    {R : MetricFlowPair.{0} (Ioc (-S) 0)}
    {C : MetricFlow.Correspondence.{0, 0} (fun o => (limitRowFamilyOn Z φ R o).flow)
      (Ioc (-S) 0)} (hZ : IsLimitRowSlabLimitOn Z φ (Ioc (-S) 0) R C)
    {a : ℝ} (hSa : -S < a) (ha : a < 0) {M : ℕ} (hlt : ∀ k, (Z (φ (k + M))).shiftStart < a)
    (hSet : Setting (limitRowWindowOn Z φ R M a) (limitRowWindowCorrespondenceOn Z φ R C M a)
      (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)))
    (W : ∀ o, (limitRowWindowOn Z φ R M a o).flow.SpaceTime)
    (hconv : (limitRowWindowCorrespondenceOn Z φ R C M a).PointConvergesWithin
      (fun o => (W o).time) (fun o => (W o).point) (∅ ∩ Ioo a 0))
    {v : ℝ≥0∞} (hv : v ≠ 0)
    (ht : Tendsto (fun k => curvatureRadius (Z (φ (k + M))).S
      (limitRowWindowRowPointOn Z φ R M a k (W (some k)))
      ((Z (φ (k + M))).T + (W (some k)).time)) atTop (𝓝 v)) :
    W none ∈ smoothSet (limitRowWindowCorrespondenceOn Z φ R C M a) (∅ ∩ Ioo a 0)
      hSet.ordConnected_times (limitRowWindowOn_nontrivial hSa ha hlt hSet)
      hSet.regularPartsCompatible' := by
  have hpos : 0 < liminf (fun k => curvatureRadius (Z (φ (k + M))).S
      (limitRowWindowRowPointOn Z φ R M a k (W (some k)))
      ((Z (φ (k + M))).T + (W (some k)).time)) atTop := by
    rw [ht.liminf_eq]
    exact pos_iff_ne_zero.2 hv
  obtain ⟨r, α, hr, hα, hc⟩ :=
    limitRowWindowChartRealizationOn Z S hS φ R C hZ a M hSa hSet W hconv hpos
  exact isSmoothAt_of_eventually_chart_bounds W hconv (limitRowWindowOn_htop (W none)) hr hα hc

/-- **(Cmp-2) over (Cmp-3)** (port of `selbrCompare_of_starCompare`). Let `X` have radii
tending to `v` and `X'` converge to `z` on another window `(a', 0)` of a tail `M'`. If the radii
of `X'` do not tend to `v`, a subsequence `η` keeps them outside a neighbourhood of `v` and
tends to some `w ≠ v`. Read `X` and `X'` along `κ₂ = κ ∘ (η + M')` on the tails `M` and `0`
((Cmp-1); W1 gives the `Setting`s). The nonzero one of `v`, `w` puts the limit of its family in
`ℛ*` (`limitRowSlabLimitOn_mem_smoothSet_of_tendsto`), and (Cmp-3) gives the radii of the
other family the same limit: `v = w`. -/
theorem limitRowSlabLimitOnFamilyCompare_of_starCompare
    (hst : LimitRowSlabLimitOnStarCompareStatement E) :
    LimitRowSlabLimitOnFamilyCompareStatement E := by
  intro _ Y Z S hS φ R C hZ κ hκ z a M hSa hsw X hX hconv v ht a' M' hSa' _hSet' hsw' X' hX'
    hconv'
  by_contra hnt
  obtain ⟨U, hU, hfr⟩ := not_tendsto_iff_exists_frequently_notMem.mp hnt
  obtain ⟨η₀, hη₀, hη₀U⟩ := extraction_of_frequently_atTop hfr
  obtain ⟨w, θ, hθ, hw⟩ := CompactSpace.tendsto_subseq (fun k =>
    curvatureRadius (Z (φ (κ (η₀ k + M')))).S
      (limitRowWindowRowPointOn Z (φ ∘ κ) R M' a' (η₀ k) (X' (some (η₀ k))))
      ((Z (φ (κ (η₀ k + M')))).T + (X' (some (η₀ k))).time))
  have hwv : w ≠ v := by
    rintro rfl
    obtain ⟨k, hk⟩ := (hw.eventually hU).exists
    exact hη₀U (θ k) hk
  set η : ℕ → ℕ := η₀ ∘ θ with hη_def
  have hη : StrictMono η := hη₀.comp hθ
  set κ₂ : ℕ → ℕ := κ ∘ fun k => η k + M' with hκ₂_def
  have hκ₂ : StrictMono κ₂ := hκ.comp fun _ _ h => Nat.add_lt_add_right (hη h) M'
  have hZ₂ := isLimitRowSlabLimitOn_subseq hZ hκ₂
  have ha : a < 0 := hsw.1.trans hsw.2
  have ha' : a' < 0 := hsw'.1.trans hsw'.2
  obtain ⟨hlt₁, hS₁⟩ := limitRowSlabLimitOnSetting (E := E) Z S hS (φ ∘ κ₂) R _ hZ₂ a hSa.le M
  obtain ⟨hlt₂, hS₂⟩ := limitRowSlabLimitOnSetting (E := E) Z S hS (φ ∘ κ₂) R _ hZ₂ a' hSa'.le 0
  have hge : ∀ k, M ≤ η (k + M) := fun k => (Nat.le_add_left _ k).trans (hη.id_le _)
  have hg : StrictMono fun k => η (k + M) + M' - M := by
    intro i j hij
    have h1 := hη (show i + M < j + M by omega)
    have h2 := hge i
    change η (i + M) + M' - M < η (j + M) + M' - M
    omega
  have hidx : ∀ k, κ₂ (k + M) = κ ((η (k + M) + M' - M) + M) := by
    intro k
    have h2 := hge k
    change κ (η (k + M) + M') = _
    congr 1
    omega
  let ρr : ∀ i : ℕ, (Z i).M → ℝ → ℝ≥0∞ := fun i x t => curvatureRadius (Z i).S x ((Z i).T + t)
  obtain ⟨X₁, hX₁, hc₁, hr₁⟩ := limitRowSlabLimitOnReindex (E := E) Z φ R C ρr κ κ₂ M M a _
    hg hidx X hconv
  obtain ⟨X₂, hX₂, hc₂, hr₂⟩ := limitRowSlabLimitOnReindex (E := E) Z φ R C ρr κ κ₂ M' 0 a' η
    hη (fun k => rfl) X' hconv'
  have ht₁ : Tendsto (fun k => curvatureRadius (Z (φ (κ₂ (k + M)))).S
      (limitRowWindowRowPointOn Z (φ ∘ κ₂) R M a k (X₁ (some k)))
      ((Z (φ (κ₂ (k + M)))).T + (X₁ (some k)).time)) atTop (𝓝 v) :=
    (ht.comp hg.tendsto_atTop).congr fun k => (hr₁ k).symm
  have ht₂ : Tendsto (fun k => curvatureRadius (Z (φ (κ₂ (k + 0)))).S
      (limitRowWindowRowPointOn Z (φ ∘ κ₂) R 0 a' k (X₂ (some k)))
      ((Z (φ (κ₂ (k + 0)))).T + (X₂ (some k)).time)) atTop (𝓝 w) :=
    hw.congr fun k => (hr₂ k).symm
  have hX₁z : X₁ none = limitRowWindowPointOn Z (φ ∘ κ₂) R M a z.time.2 hsw z.point := by
    rw [hX₁]
    exact hX
  have hX₂z : X₂ none = limitRowWindowPointOn Z (φ ∘ κ₂) R 0 a' z.time.2 hsw' z.point := by
    rw [hX₂]
    exact hX'
  rcases eq_or_ne v 0 with hv0 | hv0
  · have hw0 : w ≠ 0 := hv0 ▸ hwv
    have hsm := limitRowSlabLimitOn_mem_smoothSet_of_tendsto hS hZ₂ hSa' ha' hlt₂ hS₂ X₂ hc₂
      hw0 ht₂
    have h := hst Z S hS φ R C hZ κ₂ hκ₂ z a' 0 hSa' ha' hlt₂ hS₂ hsw' X₂ hX₂z hc₂ hsm w ht₂
      a M hSa hS₁ hsw X₁ hX₁z hc₁
    exact hwv (tendsto_nhds_unique h ht₁)
  · have hsm := limitRowSlabLimitOn_mem_smoothSet_of_tendsto hS hZ₂ hSa ha hlt₁ hS₁ X₁ hc₁
      hv0 ht₁
    have h := hst Z S hS φ R C hZ κ₂ hκ₂ z a M hSa ha hlt₁ hS₁ hsw X₁ hX₁z hc₁ hsm v ht₁
      a' 0 hSa' hS₂ hsw' X₂ hX₂z hc₂
    exact hwv (tendsto_nhds_unique ht₂ h)

/-! ## The glue -/

/-- **(Cmp) over (Cmp-1) and (Cmp-2)**. Along `κ ∘ ρ ∘ σ`, the family `X` read along `ρ ∘ σ`
(Cmp-1, `limitRowSlabLimitOnReindex`) is a window family of tail `0` with radii tending to `v`
(the radii of `X` tend to `v` along `ρ`, hence along `ρ ∘ σ`); (Cmp-2) gives the window clause
along `κ ∘ ρ ∘ σ`. -/
theorem limitRowSlabLimitOnCompare_of_familyCompare
    (hfc : LimitRowSlabLimitOnFamilyCompareStatement E) :
    LimitRowSlabLimitOnCompareStatement E := by
  intro _ Y Z S hS φ R C hZ κ hκ z a hSa hsw X hX hconv ρ hρ v hv σ hσ
  have hκ' : StrictMono ((κ ∘ ρ) ∘ σ) := (hκ.comp hρ).comp hσ
  obtain ⟨X₁, hX₁, hc₁, hr₁⟩ := limitRowSlabLimitOnReindex (E := E) Z φ R C
    (fun i x t => curvatureRadius (Z i).S x ((Z i).T + t)) κ ((κ ∘ ρ) ∘ σ) 0 0 a (ρ ∘ σ)
    (hρ.comp hσ) (fun k => rfl) X hconv
  have hX₁z : X₁ none = limitRowWindowPointOn Z (φ ∘ ((κ ∘ ρ) ∘ σ)) R 0 a z.time.2 hsw
      z.point := by
    rw [hX₁]
    exact hX
  exact hfc Z S hS φ R C hZ _ hκ' z a 0 hSa hsw X₁ hX₁z hc₁ v
    ((hv.comp hσ.tendsto_atTop).congr fun k => (hr₁ k).symm)

/-- **(Cmp) over (Cmp-3)**: (Cmp-1) and (Real) are proved. -/
theorem limitRowSlabLimitOnCompare_of_starCompare
    (hst : LimitRowSlabLimitOnStarCompareStatement E) :
    LimitRowSlabLimitOnCompareStatement E :=
  limitRowSlabLimitOnCompare_of_familyCompare
    (limitRowSlabLimitOnFamilyCompare_of_starCompare hst)

/-! ## (Cmp-3) by the port of the proved full-slab comparison -/

/-- **A window family on a shorter window** (port of `selbr_window_shrink` to limits over a
time set `A`). A family converging within `(a, 0)` to the window point of `y` at time `s > b`,
`a ≤ b`, gives a family converging within `(b, 0)` to the window point of `y`, which agrees with
the original family (time and point of the row manifold) for large indices. -/
theorem limitRowOn_window_shrink [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{0} E Y} {φ : ℕ → ℕ} {A : Set ℝ} {R : MetricFlowPair.{0} A}
    (C : MetricFlow.Correspondence.{0, 0} (fun o => (limitRowFamilyOn Z φ R o).flow) A)
    {M : ℕ} {a b : ℝ} (hab : a ≤ b) (hlt : ∀ j, (Z (φ (j + M))).shiftStart < a)
    {s : ℝ} (hs : s ∈ R.times) (hsa : s ∈ Ioo a 0) (hsb : s ∈ Ioo b 0)
    (y : R.flow.Slice ⟨s, hs⟩)
    (X : ∀ o, (limitRowWindowOn Z φ R M a o).flow.SpaceTime)
    (hX : X none = limitRowWindowPointOn Z φ R M a hs hsa y)
    (hconv : (limitRowWindowCorrespondenceOn Z φ R C M a).PointConvergesWithin
      (fun o => (X o).time) (fun o => (X o).point) (∅ ∩ Ioo a 0)) :
    ∃ X' : ∀ o, (limitRowWindowOn Z φ R M b o).flow.SpaceTime,
      X' none = limitRowWindowPointOn Z φ R M b hs hsb y ∧
      (limitRowWindowCorrespondenceOn Z φ R C M b).PointConvergesWithin
        (fun o => (X' o).time) (fun o => (X' o).point) (∅ ∩ Ioo b 0) ∧
      ∀ᶠ k in atTop, ((X' (some k)).time : ℝ) = (X (some k)).time ∧
        (show (Z (φ (k + M))).M from (X' (some k)).point.val) = (X (some k)).point.val := by
  have hb : b < ((X none).time : ℝ) := by
    rw [hX]
    exact hsb.1
  set t₀ : ℝ := ((X none).time : ℝ) with ht₀
  have ht₀w : t₀ ∈ Ioo a 0 := (X none).time.2.1.2
  have hmem : ∀ k, t₀ ∈ (limitRowWindowOn Z φ R M a (some k)).times := fun k =>
    ⟨⟨⟨(hlt k).le.trans ht₀w.1.le, ht₀w.2.le⟩, ht₀w⟩,
      (Z (φ (k + M))).slabPair_isFullyDefinedOn ⟨(hlt k).le.trans ht₀w.1.le, ht₀w.2.le⟩⟩
  let d : ∀ k, (limitRowWindowOn Z φ R M a (some k)).flow.SpaceTime := fun k =>
    ⟨⟨t₀, hmem k⟩, Classical.choice (MetricFlowPair.nonempty_slice _ ⟨t₀, hmem k⟩)⟩
  let Xt : ∀ o, (limitRowWindowOn Z φ R M a o).flow.SpaceTime := fun o =>
    match o with
    | none => X none
    | some k => if b < ((X (some k)).time : ℝ) then X (some k) else d k
  have htime : Tendsto (fun k => ((X (some k)).time : ℝ)) atTop (𝓝 t₀) := hconv.1
  have hev : ∀ᶠ k in atTop, b < ((X (some k)).time : ℝ) :=
    htime.eventually (lt_mem_nhds hb)
  have he : ∀ᶠ k in atTop, X (some k) = Xt (some k) := by
    filter_upwards [hev] with k hk
    exact (ite_eq_left hk).symm
  have hct := hconv.congr_eventually (y := Xt) rfl he
  have hXt : ∀ o, ((Xt o).time : ℝ) ∈ Ioo b 0 := by
    intro o
    cases o with
    | none => exact ⟨hb, ht₀w.2⟩
    | some k =>
      change ((if b < ((X (some k)).time : ℝ) then X (some k) else d k).time : ℝ) ∈ Ioo b 0
      split_ifs with h
      · exact ⟨h, (X (some k)).time.2.1.2.2⟩
      · exact ⟨hb, ht₀w.2⟩
  have hsub : Ioo b 0 ⊆ Ioo a 0 := Ioo_subset_Ioo_left hab
  have hsh := restrictCorrespondence_pointConvergesWithin_shrink (limitRowTailOn Z φ R M)
    (C.reindex (Option.map (fun k => k + M))) hsub (fun o => (Xt o).time) hXt
    (fun o => (Xt o).point) ∅ hct
  have key : ∀ (x : (limitRowWindowOn Z φ R M a none).flow.SpaceTime)
      (hx : (x.time : ℝ) ∈ Ioo b 0), x = limitRowWindowPointOn Z φ R M a hs hsa y →
      (⟨⟨x.time, ⟨⟨x.time.2.1.1, hx⟩, x.time.2.2⟩⟩, x.point⟩ :
        (limitRowWindowOn Z φ R M b none).flow.SpaceTime) =
        limitRowWindowPointOn Z φ R M b hs hsb y := by
    rintro x hx rfl
    rfl
  refine ⟨fun o => ⟨⟨(Xt o).time, ⟨⟨(Xt o).time.2.1.1, hXt o⟩, (Xt o).time.2.2⟩⟩,
    (Xt o).point⟩, key (X none) (hXt none) hX, hsh, ?_⟩
  filter_upwards [hev] with k hk
  have hk' : Xt (some k) = X (some k) := ite_eq_left hk
  exact ⟨congrArg (fun w : (limitRowWindowOn Z φ R M a (some k)).flow.SpaceTime =>
      (w.time : ℝ)) hk',
    congrArg (fun w : (limitRowWindowOn Z φ R M a (some k)).flow.SpaceTime =>
      (show (Z (φ (k + M))).M from w.point.val)) hk'⟩

/-- **`Cl_rrm_RRstar_conv` (b) on one window over `(-S, 0]`** (port of
`selbr_window_compare_of_smooth_gen` / `selbr_window_compare_of_smooth`, original rows at
`Tᵢ + t`). On one window `(a, 0)`, `-S < a`, of one tail with its `Setting`, two families
converging to the same limit point in `ℛ*` have the same limit of radii: the uniform charts of
Lemma 9.23, the fixed worldlines of window-row charts (`tendsto_edist_of_worldline`) and
`curvatureRadius_liminf_limsup_eq_of_tendsto`. -/
theorem limitRowOn_window_compare_of_smooth [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{0} E Y} {φ : ℕ → ℕ} {Sb : ℝ} {R : MetricFlowPair.{0} (Ioc (-Sb) 0)}
    {C : MetricFlow.Correspondence.{0, 0} (fun o => (limitRowFamilyOn Z φ R o).flow)
      (Ioc (-Sb) 0)}
    {a : ℝ} (hSa : -Sb < a) (ha : a < 0) {M : ℕ} (hlt : ∀ j, (Z (φ (j + M))).shiftStart < a)
    (hS : Setting (limitRowWindowOn Z φ R M a) (limitRowWindowCorrespondenceOn Z φ R C M a)
      (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)))
    (X X' : ∀ o, (limitRowWindowOn Z φ R M a o).flow.SpaceTime) (h0 : X' none = X none)
    (hconv : (limitRowWindowCorrespondenceOn Z φ R C M a).PointConvergesWithin
      (fun o => (X o).time) (fun o => (X o).point) (∅ ∩ Ioo a 0))
    (hconv' : (limitRowWindowCorrespondenceOn Z φ R C M a).PointConvergesWithin
      (fun o => (X' o).time) (fun o => (X' o).point) (∅ ∩ Ioo a 0))
    (hsm : X none ∈ smoothSet (limitRowWindowCorrespondenceOn Z φ R C M a) (∅ ∩ Ioo a 0)
      hS.ordConnected_times (limitRowWindowOn_nontrivial hSa ha hlt hS)
      hS.regularPartsCompatible')
    {v : ℝ≥0∞} (ht : Tendsto (fun k => curvatureRadius (Z (φ (k + M))).S
      (X (some k)).point.val ((Z (φ (k + M))).T + ((X (some k)).time : ℝ))) atTop (𝓝 v)) :
    Tendsto (fun k => curvatureRadius (Z (φ (k + M))).S (X' (some k)).point.val
      ((Z (φ (k + M))).T + ((X' (some k)).time : ℝ))) atTop (𝓝 v) := by
  obtain ⟨W, hW, hcharts⟩ := uniformChartAt_of_export
    (P := limitRowWindowOn Z φ R M a) (C := limitRowWindowCorrespondenceOn Z φ R C M a)
    (J := ∅ ∩ Ioo a 0) _ _ _ (lemma923_chart_uniform_bounded hS _ _ _) (X none) hsm
    (limitRowWindowOn_htop (X none))
  have hext : ∀ (Xs : ∀ o, (limitRowWindowOn Z φ R M a o).flow.SpaceTime) (κ : ℕ → ℕ),
      (fun o : Option ℕ => Xs (o.map κ)) = extend
        (P := fun o : Option ℕ => limitRowWindowOn Z φ R M a (o.map κ))
        (Xs none) (fun k => Xs (some (κ k))) := by
    intro Xs κ
    funext o
    cases o <;> rfl
  have hprox : Tendsto (fun k => DifferentialGeometry.riemannianEDistOf ((Z (φ (k + M))).shiftMetric
      ((X (some k)).time : ℝ)) (X (some k)).point.val (X' (some k)).point.val) atTop (𝓝 0) := by
    apply ENNReal.tendsto_nhds_zero.mpr
    intro ε hε
    apply eventually_of_forall_subseq
    intro σ hσ
    obtain ⟨ns, hns, Q, hcover, hbelow⟩ := hcharts σ hσ
    have hm : StrictMono (σ ∘ ns) := hσ.comp hns
    obtain ⟨⟨p, t⟩, hpt⟩ := hcover (mem_of_mem_nhds hW)
    obtain ⟨s, hs, hts⟩ := hbelow (Q.lim.toSpaceTime (p, t)) ⟨(p, t), rfl⟩
    have hti := Q.mem_interior_times (hS.comp_strictMono hm) p t.2 (hS.fullyDefined none hs) hts
    have hx := (pointConvergesWithin_congr (hext X (σ ∘ ns)) _).mp (hconv.comp_strictMono hm)
    have hx' := (pointConvergesWithin_congr (hext X' (σ ∘ ns)) _).mp
      (hconv'.comp_strictMono hm)
    rw [h0, ← hpt] at hx'
    rw [← hpt] at hx
    have hd := tendsto_edist_of_worldline
      (P := fun o : Option ℕ => limitRowWindowOn Z φ R M a (o.map (σ ∘ ns)))
      (C := (limitRowWindowCorrespondenceOn Z φ R C M a).reindex (Option.map (σ ∘ ns)))
      (M := fun k => (Z (φ ((σ ∘ ns) k + M))).M)
      (fun k (z : (limitRowWindowOn Z φ R M a (some ((σ ∘ ns) k))).flow.SpaceTime) =>
        (show (Z (φ ((σ ∘ ns) k + M))).M from z.point.val))
      (fun k t => DifferentialGeometry.riemannianEDistOf ((Z (φ ((σ ∘ ns) k + M))).shiftMetric t))
      (fun k t => DifferentialGeometry.riemannianEDistOf_comm _)
      (fun k t => DifferentialGeometry.riemannianEDistOf_triangle _)
      (fun k c t ht y z => rfl)
      (fun k c _ _ hab y s t => LimitRow.windowRegularChart_worldline _ a (hlt _) c
        (hS.hConcentrated (some ((σ ∘ ns) k))) hab y s t)
      Q p hti (fun k => X (some ((σ ∘ ns) k))) (fun k => X' (some ((σ ∘ ns) k))) hx hx'
    exact ⟨ns, hns, ENNReal.tendsto_nhds_zero.mp hd ε hε⟩
  have h1 : Tendsto (fun k => ((X (some k)).time : ℝ)) atTop (𝓝 ((X none).time : ℝ)) :=
    hconv.1
  have h2 : Tendsto (fun k => ((X' (some k)).time : ℝ)) atTop (𝓝 ((X' none).time : ℝ)) :=
    hconv'.1
  rw [h0] at h2
  have hgap : Tendsto (fun k => |((Z (φ (k + M))).T + ((X' (some k)).time : ℝ)) -
      ((Z (φ (k + M))).T + ((X (some k)).time : ℝ))|) atTop (𝓝 0) := by
    have h := (h2.sub h1).abs
    rw [sub_self, abs_zero] at h
    refine h.congr fun k => ?_
    congr 1
    ring
  have hdist : Tendsto (fun k => DifferentialGeometry.riemannianEDistOf
      ((Z (φ (k + M))).S.base.metric ((Z (φ (k + M))).T + ((X (some k)).time : ℝ)))
      (X (some k)).point.val
      (X' (some k)).point.val) atTop (𝓝 0) := by
    refine hprox.congr fun k => ?_
    rw [LimitRow.shiftMetric_apply]
  obtain ⟨hli, hls⟩ := curvatureRadius_liminf_limsup_eq_of_tendsto
    (fun k => (Z (φ (k + M))).S) (fun k => (Z (φ (k + M))).isSolutionOn)
    (fun k => (Z (φ (k + M))).interval) (fun k => (Z (φ (k + M))).regular)
    (fun k => (X (some k)).point.val) (fun k => (X' (some k)).point.val)
    (fun k => (Z (φ (k + M))).T + ((X' (some k)).time : ℝ))
    (fun k => (Z (φ (k + M))).T + ((X (some k)).time : ℝ))
    (Eventually.of_forall fun k => ⟨(Z (φ (k + M))).T_add_mem_D (X' (some k)).time.2.1.1,
      (Z (φ (k + M))).T_add_mem_D (X (some k)).time.2.1.1⟩) hgap hdist
  have hl1 : liminf (fun k => curvatureRadius (Z (φ (k + M))).S (X' (some k)).point.val
      ((Z (φ (k + M))).T + ((X' (some k)).time : ℝ))) atTop = v :=
    hli.symm.trans ht.liminf_eq
  have hl2 : limsup (fun k => curvatureRadius (Z (φ (k + M))).S (X' (some k)).point.val
      ((Z (φ (k + M))).T + ((X' (some k)).time : ℝ))) atTop = v :=
    hls.symm.trans ht.limsup_eq
  exact tendsto_of_liminf_eq_limsup hl1 hl2

/-- **The window clause from one family with nonzero radius limit** over `(-S, 0]` (port of
`selbr_windowConv_of_ne_zero`; `Cl_rrm_RRstar_conv` (a),(b), l.4777–4791). Read `X` and a
second family `X'` on the common tail `M + M'` (Cmp-1) and the common window `(max a a', 0)`
(`limitRowOn_window_shrink`; W1 gives the `Setting`). There `v ≠ 0` puts the limit in `ℛ*`
(`limitRowSlabLimitOn_mem_smoothSet_of_tendsto`), and `limitRowOn_window_compare_of_smooth`
applies. -/
theorem limitRowSlabLimitOn_windowConv_of_ne_zero [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{0} E Y} {S : ℝ} (hS : ∀ k, S < (Z k).tolerance⁻¹) {φ : ℕ → ℕ}
    {R : MetricFlowPair.{0} (Ioc (-S) 0)}
    {C : MetricFlow.Correspondence.{0, 0} (fun o => (limitRowFamilyOn Z φ R o).flow)
      (Ioc (-S) 0)} (hZ : IsLimitRowSlabLimitOn Z φ (Ioc (-S) 0) R C)
    {κ : ℕ → ℕ} (hκ : StrictMono κ) {z : R.flow.SpaceTime} {v : ℝ≥0∞} (hv : v ≠ 0)
    {a : ℝ} {M : ℕ} (hSa : -S < a) (hsw : (z.time : ℝ) ∈ Ioo a 0)
    (X : ∀ o, (limitRowWindowOn Z (φ ∘ κ) R M a o).flow.SpaceTime)
    (hX : X none = limitRowWindowPointOn Z (φ ∘ κ) R M a z.time.2 hsw z.point)
    (hconv : (limitRowWindowCorrespondenceOn Z (φ ∘ κ) R
      (limitRowSubseqCorrespondenceOn Z φ R C κ) M a).PointConvergesWithin
        (fun o => (X o).time) (fun o => (X o).point) (∅ ∩ Ioo a 0))
    (ht : Tendsto (fun k => curvatureRadius (Z (φ (κ (k + M)))).S
      (limitRowWindowRowPointOn Z (φ ∘ κ) R M a k (X (some k)))
      ((Z (φ (κ (k + M)))).T + (X (some k)).time)) atTop (𝓝 v)) :
    LimitRowWindowConvOn Z φ S R C κ z v := by
  intro a' M' hSa' _ hsw' X' hX' hconv'
  set b : ℝ := max a a' with hb_def
  have hb0 : b < 0 := max_lt (hsw.1.trans hsw.2) (hsw'.1.trans hsw'.2)
  have hbz : (z.time : ℝ) ∈ Ioo b 0 := ⟨max_lt hsw.1 hsw'.1, hsw.2⟩
  have hSb : -S < b := lt_of_lt_of_le hSa (le_max_left a a')
  have hZκ := isLimitRowSlabLimitOn_subseq hZ hκ
  obtain ⟨hlt₃, hS₃⟩ := limitRowSlabLimitOnSetting (E := E) Z S hS (φ ∘ κ) R _ hZκ b hSb.le
    (M + M')
  obtain ⟨hlt₁, -⟩ := limitRowSlabLimitOnSetting (E := E) Z S hS (φ ∘ κ) R _ hZκ a hSa.le
    (M + M')
  obtain ⟨hlt₂, -⟩ := limitRowSlabLimitOnSetting (E := E) Z S hS (φ ∘ κ) R _ hZκ a' hSa'.le
    (M + M')
  let ρr : ∀ i : ℕ, (Z i).M → ℝ → ℝ≥0∞ := fun i x t => curvatureRadius (Z i).S x ((Z i).T + t)
  have hg : StrictMono fun k => k + M' := fun _ _ h => Nat.add_lt_add_right h M'
  obtain ⟨X₁, hX₁, hc₁, hr₁⟩ := limitRowSlabLimitOnReindex (E := E) Z φ R C ρr κ κ M (M + M') a
    (fun k => k + M') hg (fun k => congrArg κ (by omega)) X hconv
  have hg' : StrictMono fun k => k + M := fun _ _ h => Nat.add_lt_add_right h M
  obtain ⟨X₂, hX₂, hc₂, hr₂⟩ := limitRowSlabLimitOnReindex (E := E) Z φ R C ρr κ κ M' (M + M')
    a' (fun k => k + M) hg' (fun k => congrArg κ (by omega)) X' hconv'
  have hX₁z : X₁ none = limitRowWindowPointOn Z (φ ∘ κ) R (M + M') a z.time.2 hsw z.point := by
    rw [hX₁]
    exact hX
  have hX₂z : X₂ none = limitRowWindowPointOn Z (φ ∘ κ) R (M + M') a' z.time.2 hsw'
      z.point := by
    rw [hX₂]
    exact hX'
  obtain ⟨Y₁, hY₁, hd₁, he₁⟩ := limitRowOn_window_shrink _ (le_max_left a a') hlt₁ z.time.2
    hsw hbz z.point X₁ hX₁z hc₁
  obtain ⟨Y₂, hY₂, hd₂, he₂⟩ := limitRowOn_window_shrink _ (le_max_right a a') hlt₂ z.time.2
    hsw' hbz z.point X₂ hX₂z hc₂
  have ht₁ : Tendsto (fun k => ρr (φ (κ (k + (M + M'))))
      (Y₁ (some k)).point.val ((Y₁ (some k)).time : ℝ)) atTop (𝓝 v) := by
    have h := (ht.comp hg.tendsto_atTop).congr fun k => (hr₁ k).symm
    refine h.congr' ?_
    filter_upwards [he₁] with k hk
    exact (congrArg₂ (ρr (φ (κ (k + (M + M'))))) hk.2 hk.1).symm
  have hsm := limitRowSlabLimitOn_mem_smoothSet_of_tendsto hS hZκ hSb hb0 hlt₃ hS₃ Y₁ hd₁ hv
    ht₁
  have h0 : Y₂ none = Y₁ none := hY₂.trans hY₁.symm
  have hfin := limitRowOn_window_compare_of_smooth hSb hb0 hlt₃ hS₃ Y₁ Y₂ h0 hd₁ hd₂ hsm ht₁
  have h2 : Tendsto (fun k => ρr (φ (κ (k + (M + M'))))
      (X₂ (some k)).point.val ((X₂ (some k)).time : ℝ)) atTop (𝓝 v) := by
    refine hfin.congr' ?_
    filter_upwards [he₂] with k hk
    exact congrArg₂ (ρr (φ (κ (k + (M + M'))))) hk.2 hk.1
  have h3 := h2.congr fun k => hr₂ k
  exact (tendsto_add_atTop_iff_nat M).mp h3

/-- **(Cmp-2) proved** (the argument of `limitRowSlabLimitOnFamilyCompare_of_starCompare`, with
`limitRowSlabLimitOn_windowConv_of_ne_zero` in place of (Cmp-3)): if the radii of `X'` do not
tend to `v`, a subsequence has radii tending to some `w ≠ v`; the nonzero one of `v`, `w`
spreads its limit to the other family. -/
theorem limitRowSlabLimitOnFamilyCompare : LimitRowSlabLimitOnFamilyCompareStatement E := by
  intro _ Y Z S hS φ R C hZ κ hκ z a M hSa hsw X hX hconv v ht a' M' hSa' _hSet' hsw' X' hX'
    hconv'
  by_contra hnt
  obtain ⟨U, hU, hfr⟩ := not_tendsto_iff_exists_frequently_notMem.mp hnt
  obtain ⟨η₀, hη₀, hη₀U⟩ := extraction_of_frequently_atTop hfr
  obtain ⟨w, θ, hθ, hw⟩ := CompactSpace.tendsto_subseq (fun k =>
    curvatureRadius (Z (φ (κ (η₀ k + M')))).S
      (limitRowWindowRowPointOn Z (φ ∘ κ) R M' a' (η₀ k) (X' (some (η₀ k))))
      ((Z (φ (κ (η₀ k + M')))).T + (X' (some (η₀ k))).time))
  have hwv : w ≠ v := by
    rintro rfl
    obtain ⟨k, hk⟩ := (hw.eventually hU).exists
    exact hη₀U (θ k) hk
  set η : ℕ → ℕ := η₀ ∘ θ with hη_def
  have hη : StrictMono η := hη₀.comp hθ
  set κ₂ : ℕ → ℕ := κ ∘ fun k => η k + M' with hκ₂_def
  have hκ₂ : StrictMono κ₂ := hκ.comp fun _ _ h => Nat.add_lt_add_right (hη h) M'
  obtain ⟨-, hS₁⟩ := limitRowSlabLimitOnSetting (E := E) Z S hS (φ ∘ κ₂) R _
    (isLimitRowSlabLimitOn_subseq hZ hκ₂) a hSa.le M
  obtain ⟨-, hS₂⟩ := limitRowSlabLimitOnSetting (E := E) Z S hS (φ ∘ κ₂) R _
    (isLimitRowSlabLimitOn_subseq hZ hκ₂) a' hSa'.le 0
  have hge : ∀ k, M ≤ η (k + M) := fun k => (Nat.le_add_left _ k).trans (hη.id_le _)
  have hg : StrictMono fun k => η (k + M) + M' - M := by
    intro i j hij
    have h1 := hη (show i + M < j + M by omega)
    have h2 := hge i
    change η (i + M) + M' - M < η (j + M) + M' - M
    omega
  have hidx : ∀ k, κ₂ (k + M) = κ ((η (k + M) + M' - M) + M) := by
    intro k
    have h2 := hge k
    change κ (η (k + M) + M') = _
    congr 1
    omega
  let ρr : ∀ i : ℕ, (Z i).M → ℝ → ℝ≥0∞ := fun i x t => curvatureRadius (Z i).S x ((Z i).T + t)
  obtain ⟨X₁, hX₁, hc₁, hr₁⟩ := limitRowSlabLimitOnReindex (E := E) Z φ R C ρr κ κ₂ M M a _
    hg hidx X hconv
  obtain ⟨X₂, hX₂, hc₂, hr₂⟩ := limitRowSlabLimitOnReindex (E := E) Z φ R C ρr κ κ₂ M' 0 a' η
    hη (fun k => rfl) X' hconv'
  have ht₁ : Tendsto (fun k => curvatureRadius (Z (φ (κ₂ (k + M)))).S
      (limitRowWindowRowPointOn Z (φ ∘ κ₂) R M a k (X₁ (some k)))
      ((Z (φ (κ₂ (k + M)))).T + (X₁ (some k)).time)) atTop (𝓝 v) :=
    (ht.comp hg.tendsto_atTop).congr fun k => (hr₁ k).symm
  have ht₂ : Tendsto (fun k => curvatureRadius (Z (φ (κ₂ (k + 0)))).S
      (limitRowWindowRowPointOn Z (φ ∘ κ₂) R 0 a' k (X₂ (some k)))
      ((Z (φ (κ₂ (k + 0)))).T + (X₂ (some k)).time)) atTop (𝓝 w) :=
    hw.congr fun k => (hr₂ k).symm
  have hX₁z : X₁ none = limitRowWindowPointOn Z (φ ∘ κ₂) R M a z.time.2 hsw z.point := by
    rw [hX₁]
    exact hX
  have hX₂z : X₂ none = limitRowWindowPointOn Z (φ ∘ κ₂) R 0 a' z.time.2 hsw' z.point := by
    rw [hX₂]
    exact hX'
  rcases eq_or_ne v 0 with hv0 | hv0
  · have hw0 : w ≠ 0 := hv0 ▸ hwv
    have h := limitRowSlabLimitOn_windowConv_of_ne_zero hS hZ hκ₂ hw0 hSa' hsw' X₂ hX₂z hc₂
      ht₂ a M hSa hS₁ hsw X₁ hX₁z hc₁
    exact hwv (tendsto_nhds_unique h ht₁)
  · have h := limitRowSlabLimitOn_windowConv_of_ne_zero hS hZ hκ₂ hv0 hSa hsw X₁ hX₁z hc₁ ht₁
      a' 0 hSa' hS₂ hsw' X₂ hX₂z hc₂
    exact hwv (tendsto_nhds_unique ht₂ h)

/-- **(Cmp-3) proved**: (Cmp-2) without its `ℛ*` hypothesis. -/
theorem limitRowSlabLimitOnStarCompare : LimitRowSlabLimitOnStarCompareStatement E := by
  intro _ Y Z S hS φ R C hZ κ hκ z a M hSa _ _ _ hsw X hX hconv _ v ht
  exact limitRowSlabLimitOnFamilyCompare Z S hS φ R C hZ κ hκ z a M hSa hsw X hX hconv v ht

/-- **(Cmp) `LimitRowSlabLimitOnCompareStatement E` proved** (Claim 15.17 across windows in
hereditary form, on a limit over `(-S, 0]`). -/
theorem limitRowSlabLimitOnCompare : LimitRowSlabLimitOnCompareStatement E :=
  limitRowSlabLimitOnCompare_of_familyCompare limitRowSlabLimitOnFamilyCompare

end RicciFlow.Bamler.Structure
