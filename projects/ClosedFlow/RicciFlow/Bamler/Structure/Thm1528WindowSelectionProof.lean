/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1528SelectionBridge
import RicciFlow.Bamler.Structure.Thm1560WindowNullProof

/-! # The window selection children of `Lem_tdrrm`(a), over the window comparison

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Lemma 15.16(a) (`Lem_tdrrm`(a),
l.4741–4745, proof l.4770–4860): `Cl_rrm_conv_pt` (l.4794–4810) and the extension claim
(l.4834–4860), in the window form of `Thm1528SelectionBridge.lean`.

## Why Lane C's proof does not apply verbatim

`noncollapsedRFLimitTdrrm` is stated for `NoncollapsedRFLimit n Y₀ τ₀ T∞`: universe `0`, rows
modelled on `𝓡 n`, open row domains `(-Tᵢ, 0)`, one correspondence with no windows. A limit row
`LimitRow.{u} E Y` lives in an arbitrary universe `u` over an arbitrary model `E`, its rows are
the closed slabs `[shiftStart, 0]`, and the window clause `SelbrWindowConv` quantifies over all
windows `(a, 0)` and all far tails. So C's theorems cannot be instantiated; their generic cores
are reused instead (`exists_pointConvergesWithin_of_full_times`, the sequential compactness of
`[0, ∞]` as in `tdrrm_pointSelection_of_children`, the window transport of
`selbrWindowConv_of_shift`).

## Proved here, for an arbitrary row radius `ρr`

* `selbr_window_reindex` — a window family of `(κ, M)` read along a strict reindexing `g` with
  `κ' (k + M') = κ (g k + M)` is a window family of `(κ', M')` with the same limit point;
* `selbrWindowConv_of_time_nonneg` — the window clause is vacuous at the pole slice;
* `selbrPointSelection_of_compare` — `SelbrPointSelection` from the window comparison
  `SelbrCompare`: one window family `X₀` of `κ` at the window `(t(z) - 1, 0)`, radii converging
  along `ρ'`, and along every further subsequence the family `X₀` read along it is compared with
  every window family (`Cl_rrm_conv_pt` in hereditary form);
* `selbrExtension_of_compare` — `SelbrExtension` from `SelbrCompare` and the single-family
  extension `SelbrFamilyExtension`.

For the original row radius, also:

* `selbr_mem_smoothSet_of_tendsto` — `Cl_rrm_RRstar_conv` (a) on a window: a nonzero radius
  limit puts the limit in `ℛ*` (the proved `limitRowWindowChartRealization`);
* `selbrCompare_of_starCompare` — `SelbrCompare` from its restriction `SelbrStarCompare` to
  limits in `ℛ*` (the case split of `tdrrm_pointSelection_of_children`, with windows).

## Headlines

* `thm1528WindowPointSelection_of_starCompare`, `thm1528WindowExtension_of_starCompare`,
  `thm1528RadiusSelection_of_windowChildren` (original row radius);
* `thm1560WindowPointSelection_of_compare`, `thm1560WindowExtension_of_children`,
  `thm1560WindowRadius_of_windowChildren` (slab radius).

## Children (open)

* `Thm1528WindowStarCompareStatement` — `Cl_rrm_RRstar_conv` (b) (l.4778–4791) across windows:
  at a limit in `ℛ*` of one window, the radii of every window family have the same limit. This
  carries the window-agreement clause.
* `Thm1560WindowCompareStatement` — Claim 15.17(a),(b) across windows for the slab radius (no
  chart realization from the slab radius is available, so (a) is not split off).
* `Thm1528WindowFamilyExtensionStatement`, `Thm1560WindowFamilyExtensionStatement` — the
  extension claim (l.4834–4860) on one window: hereditary window values on a countable `Q` give
  at every point of negative time one window family whose radii converge along `κ`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence DifferentialGeometry.PDE.RicciFlow
open scoped ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## Reindexing window families -/

/-- **Reindexing a window family.** If `κ' (k + M') = κ (g k + M)` with `g` strictly increasing,
a window family `X` of `(κ, M)` on `(a, 0)` read along `g` is a window family of `(κ', M')` on
`(a, 0)` with the same limit point, converging within the window correspondence, and with the
same row radii. -/
theorem selbr_window_reindex [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))) (ρr : ∀ i : ℕ, (Z i).M → ℝ → ℝ≥0∞)
    {κ κ' : ℕ → ℕ} {M M' : ℕ} {a : ℝ} {g : ℕ → ℕ} (hg : StrictMono g)
    (hidx : ∀ k, κ' (k + M') = κ (g k + M))
    (X : ∀ o, (limitRowWindow Z (φ ∘ κ) R M a o).flow.SpaceTime)
    (hconv : (limitRowWindowCorrespondence Z (φ ∘ κ) R (thm1528SubseqCorrespondence Z φ R C κ)
      M a).PointConvergesWithin (fun o => (X o).time) (fun o => (X o).point) (∅ ∩ Ioo a 0)) :
    ∃ X' : ∀ o, (limitRowWindow Z (φ ∘ κ') R M' a o).flow.SpaceTime,
      X' none = X none ∧
      (limitRowWindowCorrespondence Z (φ ∘ κ') R (thm1528SubseqCorrespondence Z φ R C κ')
        M' a).PointConvergesWithin (fun o => (X' o).time) (fun o => (X' o).point)
          (∅ ∩ Ioo a 0) ∧
      ∀ k, ρr (φ (κ' (k + M'))) (X' (some k)).point.val ((X' (some k)).time : ℝ) =
        ρr (φ (κ (g k + M))) (X (some (g k))).point.val ((X (some (g k))).time : ℝ) := by
  let Q : ℕ → Type u := fun i =>
    (((Z i).slabPair).restrict
      (inter_subset_left : Icc (Z i).shiftStart 0 ∩ Ioo a 0 ⊆ _)).flow.SpaceTime
  let X' : ∀ o, (limitRowWindow Z (φ ∘ κ') R M' a o).flow.SpaceTime :=
    fun o => match o with
    | none => X none
    | some k => cast (congrArg (fun j => Q (φ j)) (hidx k).symm) (X (some (g k)))
  let G : Option ℕ → Option ℕ := fun o =>
    Option.map κ (Option.map (· + M) (Option.map g o))
  let Xb : ∀ o, ((limitRowFamily Z φ R (G o)).restrict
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
    (thm1528_subseq_domains_eq Z φ κ) (thm1528_subseq_family_heq Z φ κ R)
    (thm1528SubseqCorrespondence_heq Z φ R C κ) hXb h1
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
  have h3 := selbr_window_transport_symm (W := Ioo a 0) (J := ∅ ∩ Ioo a 0) C
    (Option.map κ') (Option.map (· + M')) G hG
    (thm1528_subseq_domains_eq Z φ κ') (thm1528_subseq_family_heq Z φ κ' R)
    (thm1528SubseqCorrespondence_heq Z φ R C κ') hX' h2
  have hcast : ∀ (j j' : ℕ) (e : j' = j) (x : Q (φ j')),
      ρr (φ j) (cast (congrArg (fun j => Q (φ j)) e) x).point.val
          ((cast (congrArg (fun j => Q (φ j)) e) x).time : ℝ) =
        ρr (φ j') x.point.val (x.time : ℝ) := by
    rintro j j' rfl x
    rfl
  exact ⟨X', rfl, h3, fun k => hcast _ _ (hidx k).symm (X (some (g k)))⟩

/-- The limit point of a window family has a window time. -/
theorem selbr_window_time_mem [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))} {M : ℕ}
    {a : ℝ} (X : ∀ o, (limitRowWindow Z φ R M a o).flow.SpaceTime) {z : R.flow.SpaceTime}
    (hX : (R.flow.restrictSpaceTimeEquiv inter_subset_right (X none)).val = z) :
    (z.time : ℝ) ∈ Ioo a 0 := by
  rw [← hX]
  exact (X none).time.2.1.2

/-- **The window clause is vacuous at the pole slice**: no window `(a, 0)` contains a time
`≥ 0`. -/
theorem selbrWindowConv_of_time_nonneg [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} (ρr : ∀ i : ℕ, (Z i).M → ℝ → ℝ≥0∞) (κ : ℕ → ℕ)
    {z : R.flow.SpaceTime} (hz : 0 ≤ (z.time : ℝ)) (v : ℝ≥0∞) :
    SelbrWindowConv Z φ R C ρr κ z v := by
  intro a M _ _ X hX _
  exact absurd (selbr_window_time_mem X hX).2 (not_lt.mpr hz)

/-! ## The window comparison and the point selection -/

/-- **Child shape: the window comparison** (Claim 15.17(a),(b) across windows). Along every
strict subsequence `κ`, if one window family converging to `z` (on some window `(a, 0)` of some
tail `M` with its `Setting`) has radii tending to `v`, then the window clause holds at `z` with
value `v` on every window of every tail. -/
def SelbrCompare [NeZero (Module.finrank ℝ E)] {Y : ℝ} (Z : ℕ → LimitRow.{u} E Y)
    (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))) (ρr : ∀ i : ℕ, (Z i).M → ℝ → ℝ≥0∞) : Prop :=
  ∀ κ : ℕ → ℕ, StrictMono κ → ∀ (z : R.flow.SpaceTime) (v : ℝ≥0∞) (a : ℝ) (M : ℕ),
    (∀ j, (Z (φ (κ (j + M)))).shiftStart < a) →
    Setting (limitRowWindow Z (φ ∘ κ) R M a)
      (limitRowWindowCorrespondence Z (φ ∘ κ) R (thm1528SubseqCorrespondence Z φ R C κ) M a)
      (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
    ∀ X : ∀ o, (limitRowWindow Z (φ ∘ κ) R M a o).flow.SpaceTime,
      (R.flow.restrictSpaceTimeEquiv inter_subset_right (X none)).val = z →
      (limitRowWindowCorrespondence Z (φ ∘ κ) R (thm1528SubseqCorrespondence Z φ R C κ) M
          a).PointConvergesWithin (fun o => (X o).time) (fun o => (X o).point)
          (∅ ∩ Ioo a 0) →
      Tendsto (fun k => ρr (φ (κ (k + M))) (X (some k)).point.val ((X (some k)).time : ℝ))
        atTop (𝓝 v) →
      SelbrWindowConv Z φ R C ρr κ z v

/-- **A window family at a point of negative time.** Along a strict subsequence `κ`, a point
`z` with `t(z) < 0` is the limit of a window family on `(t(z) - 1, 0)` of a far tail with its
`Setting` (Bamler II, `SYNThmExistencConvSeq`, `exists_pointConvergesWithin_of_full_times`). -/
theorem selbr_exists_window_family [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} (hlim : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0))
    {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} (hZ : IsLimitRowSlabLimit Z φ R C) {κ : ℕ → ℕ} (hκ : StrictMono κ)
    {z : R.flow.SpaceTime} (hz : (z.time : ℝ) < 0) :
    ∃ M : ℕ, (∀ j, (Z (φ (κ (j + M)))).shiftStart < (z.time : ℝ) - 1) ∧
      Setting (limitRowWindow Z (φ ∘ κ) R M ((z.time : ℝ) - 1))
        (limitRowWindowCorrespondence Z (φ ∘ κ) R (thm1528SubseqCorrespondence Z φ R C κ) M
          ((z.time : ℝ) - 1)) (∅ ∩ Ioo ((z.time : ℝ) - 1) 0) (bamlerHn (Module.finrank ℝ E)) ∧
      ∃ X : ∀ o, (limitRowWindow Z (φ ∘ κ) R M ((z.time : ℝ) - 1) o).flow.SpaceTime,
        (R.flow.restrictSpaceTimeEquiv inter_subset_right (X none)).val = z ∧
        (limitRowWindowCorrespondence Z (φ ∘ κ) R (thm1528SubseqCorrespondence Z φ R C κ) M
          ((z.time : ℝ) - 1)).PointConvergesWithin (fun o => (X o).time)
            (fun o => (X o).point) (∅ ∩ Ioo ((z.time : ℝ) - 1) 0) := by
  obtain ⟨N, hN⟩ := IsLimitRowSlabLimit.exists_setting_restrict hlim
    (isLimitRowSlabLimit_subseq hZ hκ) ((z.time : ℝ) - 1)
  obtain ⟨hlt, hS⟩ := hN N le_rfl
  have hsw : (z.time : ℝ) ∈ Ioo ((z.time : ℝ) - 1) 0 := ⟨by linarith, hz⟩
  have hne : ∀ k, ((limitRowWindow Z (φ ∘ κ) R N ((z.time : ℝ) - 1) (some k)).times).Nonempty :=
    fun k => ⟨z.time, hS.fullyDefined (some k)
      ⟨⟨((hlt k).trans hsw.1).le, hsw.2.le⟩, hsw⟩⟩
  obtain ⟨X, hX, hconv, -⟩ := hS.converges.exists_pointConvergesWithin_of_full_times
    (hS.ordConnected none) (fun k => hS.fullyDefined (some k)) hne hS.hConcentrated
    (limitRowWindowPoint Z (φ ∘ κ) R N ((z.time : ℝ) - 1) z.time.2 hsw z.point)
  refine ⟨N, hlt, hS, X, ?_, hconv⟩
  rw [hX]
  rfl

/-- **`Cl_rrm_conv_pt` in hereditary window form from the window comparison** (l.4794–4810).
At `t(z) = 0` the clause is vacuous. Otherwise take one window family `X₀` of `κ` converging to
`z` (`selbr_exists_window_family`) and `ρ'` with its radii converging to `v` (`[0, ∞]` is
sequentially compact); put `ρ = ρ' + M₀`. Along `κ ∘ ρ ∘ σ`, the family `X₀` read along
`k ↦ ρ' (σ (k + M₁))` is a window family of a far tail `M₁` (`selbr_window_reindex`) with radii
tending to `v`, and the comparison gives the clause. -/
theorem selbrPointSelection_of_compare [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} (hlim : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0))
    {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} (hZ : IsLimitRowSlabLimit Z φ R C) (ρr : ∀ i : ℕ, (Z i).M → ℝ → ℝ≥0∞)
    (hcmp : SelbrCompare Z φ R C ρr) : SelbrPointSelection Z φ R C ρr := by
  intro κ hκ z
  by_cases hz : (z.time : ℝ) < 0
  swap
  · exact ⟨id, strictMono_id, 0, fun σ _ =>
      selbrWindowConv_of_time_nonneg ρr _ (not_lt.mp hz) 0⟩
  obtain ⟨M₀, -, -, X₀, hX₀, hconv₀⟩ := selbr_exists_window_family hlim hZ hκ hz
  obtain ⟨v, ρ', hρ', hv⟩ := CompactSpace.tendsto_subseq (fun j =>
    ρr (φ (κ (j + M₀))) (X₀ (some j)).point.val ((X₀ (some j)).time : ℝ))
  refine ⟨fun m => ρ' m + M₀, fun _ _ h => Nat.add_lt_add_right (hρ' h) M₀, v,
    fun σ hσ => ?_⟩
  set κ'' : ℕ → ℕ := (κ ∘ fun m => ρ' m + M₀) ∘ σ with hκ''
  have hκ''m : StrictMono κ'' :=
    (hκ.comp fun _ _ h => Nat.add_lt_add_right (hρ' h) M₀).comp hσ
  obtain ⟨N₁, hN₁⟩ := IsLimitRowSlabLimit.exists_setting_restrict hlim
    (isLimitRowSlabLimit_subseq hZ hκ''m) ((z.time : ℝ) - 1)
  obtain ⟨hlt₁, hS₁⟩ := hN₁ N₁ le_rfl
  have hg : StrictMono fun k => ρ' (σ (k + N₁)) :=
    hρ'.comp (hσ.comp fun _ _ h => Nat.add_lt_add_right h N₁)
  obtain ⟨X₁, hX₁, hconv₁, hrad₁⟩ := selbr_window_reindex C ρr (κ' := κ'') (M' := N₁) hg
    (fun k => rfl) X₀ hconv₀
  refine hcmp κ'' hκ''m z v _ N₁ hlt₁ hS₁ X₁ (by rw [hX₁]; exact hX₀) hconv₁ ?_
  refine ((hv.comp ((hσ.comp fun _ _ h => Nat.add_lt_add_right h N₁).tendsto_atTop)).congr
    fun k => ?_)
  exact (hrad₁ k).symm

/-! ## The comparison from the comparison at points of `ℛ*` -/

/-- **Child shape: the window comparison at a point of `ℛ*`** (`Cl_rrm_RRstar_conv` (b) across
windows). Along every strict subsequence `κ`, if a window family converging to `z` (window
`(a, 0)`, tail `M`, with its `Setting`) has its limit in the smooth-convergence set `ℛ*` of that
window and radii tending to `v`, then the window clause holds at `z` with value `v`. -/
def SelbrStarCompare [NeZero (Module.finrank ℝ E)] {Y : ℝ} (Z : ℕ → LimitRow.{u} E Y)
    (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))) (ρr : ∀ i : ℕ, (Z i).M → ℝ → ℝ≥0∞) : Prop :=
  ∀ κ : ℕ → ℕ, StrictMono κ → ∀ (z : R.flow.SpaceTime) (v : ℝ≥0∞) (a : ℝ) (ha : a < 0)
    (M : ℕ) (hlt : ∀ j, (Z (φ (κ (j + M)))).shiftStart < a)
    (hS : Setting (limitRowWindow Z (φ ∘ κ) R M a)
      (limitRowWindowCorrespondence Z (φ ∘ κ) R (thm1528SubseqCorrespondence Z φ R C κ) M a)
      (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)))
    (X : ∀ o, (limitRowWindow Z (φ ∘ κ) R M a o).flow.SpaceTime),
      (R.flow.restrictSpaceTimeEquiv inter_subset_right (X none)).val = z →
      (limitRowWindowCorrespondence Z (φ ∘ κ) R (thm1528SubseqCorrespondence Z φ R C κ) M
          a).PointConvergesWithin (fun o => (X o).time) (fun o => (X o).point)
          (∅ ∩ Ioo a 0) →
      X none ∈ smoothSet
        (limitRowWindowCorrespondence Z (φ ∘ κ) R (thm1528SubseqCorrespondence Z φ R C κ) M a)
        (∅ ∩ Ioo a 0) hS.ordConnected_times (limitRowWindow_nontrivial ha hlt hS)
        hS.regularPartsCompatible' →
      Tendsto (fun k => ρr (φ (κ (k + M))) (X (some k)).point.val ((X (some k)).time : ℝ))
        atTop (𝓝 v) →
      SelbrWindowConv Z φ R C ρr κ z v

/-- **A positive radius limit puts the limit in `ℛ*`** (`Cl_rrm_RRstar_conv` (a), from the
proved chart realization `limitRowWindowChartRealization` and
`isSmoothAt_of_eventually_chart_bounds`), original row radius. -/
theorem selbr_mem_smoothSet_of_tendsto [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} (hlim : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0))
    {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} (hZ : IsLimitRowSlabLimit Z φ R C) {κ : ℕ → ℕ} (hκ : StrictMono κ)
    {a : ℝ} (ha : a < 0) {M : ℕ} (hlt : ∀ j, (Z (φ (κ (j + M)))).shiftStart < a)
    (hS : Setting (limitRowWindow Z (φ ∘ κ) R M a)
      (limitRowWindowCorrespondence Z (φ ∘ κ) R (thm1528SubseqCorrespondence Z φ R C κ) M a)
      (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)))
    (X : ∀ o, (limitRowWindow Z (φ ∘ κ) R M a o).flow.SpaceTime)
    (hconv : (limitRowWindowCorrespondence Z (φ ∘ κ) R (thm1528SubseqCorrespondence Z φ R C κ)
      M a).PointConvergesWithin (fun o => (X o).time) (fun o => (X o).point) (∅ ∩ Ioo a 0))
    {v : ℝ≥0∞} (hv : v ≠ 0)
    (ht : Tendsto (fun k => selbrRowRadius Z (φ (κ (k + M))) (X (some k)).point.val
      ((X (some k)).time : ℝ)) atTop (𝓝 v)) :
    X none ∈ smoothSet
      (limitRowWindowCorrespondence Z (φ ∘ κ) R (thm1528SubseqCorrespondence Z φ R C κ) M a)
      (∅ ∩ Ioo a 0) hS.ordConnected_times (limitRowWindow_nontrivial ha hlt hS)
      hS.regularPartsCompatible' := by
  have ht' : Tendsto (fun k => curvatureRadius (Z (φ (κ (k + M)))).S
      (limitRowWindowRowPoint Z (φ ∘ κ) R M a k (X (some k)))
      ((Z (φ (κ (k + M)))).T + (X (some k)).time)) atTop (𝓝 v) := ht
  have hpos : 0 < liminf (fun k => curvatureRadius (Z (φ (κ (k + M)))).S
      (limitRowWindowRowPoint Z (φ ∘ κ) R M a k (X (some k)))
      ((Z (φ (κ (k + M)))).T + (X (some k)).time)) atTop := by
    rw [ht'.liminf_eq]
    exact pos_iff_ne_zero.2 hv
  obtain ⟨r, α, hr, hα, hc⟩ := limitRowWindowChartRealization _ Z hlim (φ ∘ κ) R _
    (isLimitRowSlabLimit_subseq hZ hκ) a M hS X hconv hpos
  exact isSmoothAt_of_eventually_chart_bounds X hconv (limitRowWindow_htop (X none)) hr hα hc

/-- **The window comparison from the comparison at points of `ℛ*`**, original row radius
(Claim 15.17(a),(b)). Let `X` have radii tending to `v` and let `X'` be a family on another
window. If the radii of `X'` do not tend to `v`, a subsequence `η` keeps them outside a
neighbourhood of `v` and tends to some `w ≠ v`. Read `X` and `X'` along `κ₂ = κ ∘ (η + M')` on
far tails with their `Setting` (`selbr_window_reindex`). The one of `v`, `w` that is nonzero
puts the limit of the corresponding family in `ℛ*` (`selbr_mem_smoothSet_of_tendsto`), and the
star comparison gives the radii of the other family the same limit: `v = w`. -/
theorem selbrCompare_of_starCompare [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} (hlim : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0))
    {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} (hZ : IsLimitRowSlabLimit Z φ R C)
    (hst : SelbrStarCompare Z φ R C (selbrRowRadius Z)) :
    SelbrCompare Z φ R C (selbrRowRadius Z) := by
  intro κ hκ z v a M hlt hS X hX hconv ht a' M' hlt' hS' X' hX' hconv'
  by_contra hnt
  obtain ⟨U, hU, hfr⟩ := not_tendsto_iff_exists_frequently_notMem.mp hnt
  obtain ⟨η₀, hη₀, hη₀U⟩ := extraction_of_frequently_atTop hfr
  obtain ⟨w, θ, hθ, hw⟩ := CompactSpace.tendsto_subseq (fun k => selbrRowRadius Z
    (φ (κ (η₀ k + M'))) (X' (some (η₀ k))).point.val ((X' (some (η₀ k))).time : ℝ))
  have hwv : w ≠ v := by
    rintro rfl
    obtain ⟨k, hk⟩ := (hw.eventually hU).exists
    exact hη₀U (θ k) hk
  set η : ℕ → ℕ := η₀ ∘ θ with hη_def
  have hη : StrictMono η := hη₀.comp hθ
  set κ₂ : ℕ → ℕ := κ ∘ fun k => η k + M' with hκ₂_def
  have hκ₂ : StrictMono κ₂ := hκ.comp fun _ _ h => Nat.add_lt_add_right (hη h) M'
  have hZ₂ := isLimitRowSlabLimit_subseq hZ hκ₂
  have ha : a < 0 := (selbr_window_time_mem X hX).1.trans (selbr_window_time_mem X hX).2
  have ha' : a' < 0 :=
    (selbr_window_time_mem X' hX').1.trans (selbr_window_time_mem X' hX').2
  obtain ⟨N₁, hN₁⟩ := IsLimitRowSlabLimit.exists_setting_restrict hlim hZ₂ a
  obtain ⟨N₂, hN₂⟩ := IsLimitRowSlabLimit.exists_setting_restrict hlim hZ₂ a'
  obtain ⟨hlt₁, hS₁⟩ := hN₁ (max N₁ M) (le_max_left _ _)
  obtain ⟨hlt₂, hS₂⟩ := hN₂ N₂ le_rfl
  have hge : ∀ k, M ≤ η (k + max N₁ M) := fun k =>
    (le_max_right N₁ M).trans ((Nat.le_add_left _ k).trans (hη.id_le _))
  have hg : StrictMono fun k => η (k + max N₁ M) + M' - M := by
    intro i j hij
    have h1 := hη (show i + max N₁ M < j + max N₁ M by omega)
    have h2 := hge i
    change η (i + max N₁ M) + M' - M < η (j + max N₁ M) + M' - M
    omega
  have hidx : ∀ k, κ₂ (k + max N₁ M) = κ ((η (k + max N₁ M) + M' - M) + M) := by
    intro k
    have h2 := hge k
    change κ (η (k + max N₁ M) + M') = _
    congr 1
    omega
  obtain ⟨X₁, hX₁, hc₁, hr₁⟩ := selbr_window_reindex C (selbrRowRadius Z) (κ' := κ₂)
    (M' := max N₁ M) hg hidx X hconv
  have hg' : StrictMono fun k => η (k + N₂) := hη.comp fun _ _ h => Nat.add_lt_add_right h N₂
  obtain ⟨X₂, hX₂, hc₂, hr₂⟩ := selbr_window_reindex C (selbrRowRadius Z) (κ' := κ₂)
    (M' := N₂) hg' (fun k => rfl) X' hconv'
  have ht₁ : Tendsto (fun k => selbrRowRadius Z (φ (κ₂ (k + max N₁ M)))
      (X₁ (some k)).point.val ((X₁ (some k)).time : ℝ)) atTop (𝓝 v) :=
    (ht.comp hg.tendsto_atTop).congr fun k => (hr₁ k).symm
  have ht₂ : Tendsto (fun k => selbrRowRadius Z (φ (κ₂ (k + N₂)))
      (X₂ (some k)).point.val ((X₂ (some k)).time : ℝ)) atTop (𝓝 w) :=
    (hw.comp (tendsto_add_atTop_nat N₂)).congr fun k => (hr₂ k).symm
  have hX₁z : (R.flow.restrictSpaceTimeEquiv inter_subset_right (X₁ none)).val = z := by
    rw [hX₁]
    exact hX
  have hX₂z : (R.flow.restrictSpaceTimeEquiv inter_subset_right (X₂ none)).val = z := by
    rw [hX₂]
    exact hX'
  rcases eq_or_ne v 0 with hv0 | hv0
  · have hw0 : w ≠ 0 := hv0 ▸ hwv
    have hsm := selbr_mem_smoothSet_of_tendsto hlim hZ hκ₂ ha' hlt₂ hS₂ X₂ hc₂ hw0 ht₂
    have h := hst κ₂ hκ₂ z w a' ha' N₂ hlt₂ hS₂ X₂ hX₂z hc₂ hsm ht₂ a (max N₁ M) hlt₁ hS₁ X₁
      hX₁z hc₁
    exact hwv (tendsto_nhds_unique h ht₁)
  · have hsm := selbr_mem_smoothSet_of_tendsto hlim hZ hκ₂ ha hlt₁ hS₁ X₁ hc₁ hv0 ht₁
    have h := hst κ₂ hκ₂ z v a ha (max N₁ M) hlt₁ hS₁ X₁ hX₁z hc₁ hsm ht₁ a' N₂ hlt₂ hS₂ X₂
      hX₂z hc₂
    exact hwv (tendsto_nhds_unique ht₂ h)

/-! ## The single-family extension and the extension -/

/-- **Child shape: the extension claim on one window.** A countable `Q` such that along every
strict subsequence `κ` with hereditary window values on `Q`, every point of negative time is
the limit of one window family (on some window of some tail with its `Setting`) whose radii
converge along `κ`. -/
def SelbrFamilyExtension [NeZero (Module.finrank ℝ E)] {Y : ℝ} (Z : ℕ → LimitRow.{u} E Y)
    (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))) (ρr : ∀ i : ℕ, (Z i).M → ℝ → ℝ≥0∞) : Prop :=
  ∃ Q : Set R.flow.SpaceTime, Q.Countable ∧ ∀ κ : ℕ → ℕ, StrictMono κ →
    (∀ q ∈ Q, ∃ v : ℝ≥0∞, Hered (SelbrWindowConv Z φ R C ρr) κ q v) →
    ∀ z : R.flow.SpaceTime, (z.time : ℝ) < 0 →
      ∃ (v : ℝ≥0∞) (a : ℝ) (M : ℕ) (_ : ∀ j, (Z (φ (κ (j + M)))).shiftStart < a)
        (_ : Setting (limitRowWindow Z (φ ∘ κ) R M a)
          (limitRowWindowCorrespondence Z (φ ∘ κ) R (thm1528SubseqCorrespondence Z φ R C κ)
            M a) (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)))
        (X : ∀ o, (limitRowWindow Z (φ ∘ κ) R M a o).flow.SpaceTime),
        (R.flow.restrictSpaceTimeEquiv inter_subset_right (X none)).val = z ∧
        (limitRowWindowCorrespondence Z (φ ∘ κ) R (thm1528SubseqCorrespondence Z φ R C κ) M
            a).PointConvergesWithin (fun o => (X o).time) (fun o => (X o).point)
            (∅ ∩ Ioo a 0) ∧
        Tendsto (fun k => ρr (φ (κ (k + M))) (X (some k)).point.val ((X (some k)).time : ℝ))
          atTop (𝓝 v)

/-- **The window extension from the comparison and the single-family extension.** At a point
of negative time the single-family extension gives one window family with radii tending to `v`,
and the comparison spreads `v` to every window of every tail; at the pole slice the clause is
vacuous. -/
theorem selbrExtension_of_compare [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} (ρr : ∀ i : ℕ, (Z i).M → ℝ → ℝ≥0∞)
    (hcmp : SelbrCompare Z φ R C ρr) (hext : SelbrFamilyExtension Z φ R C ρr) :
    SelbrExtension Z φ R C ρr := by
  obtain ⟨Q, hQ, hQe⟩ := hext
  refine ⟨Q, hQ, fun κ hκ hq => ?_⟩
  have key : ∀ z, ∃ v, SelbrWindowConv Z φ R C ρr κ z v := by
    intro z
    by_cases hz : (z.time : ℝ) < 0
    · obtain ⟨v, a, M, hlt, hS, X, hX, hconv, ht⟩ := hQe κ hκ hq z hz
      exact ⟨v, hcmp κ hκ z v a M hlt hS X hX hconv ht⟩
    · exact ⟨0, selbrWindowConv_of_time_nonneg ρr κ (not_lt.mp hz) 0⟩
  choose rad hrad using key
  exact ⟨rad, hrad⟩

/-! ## The children for the original row radius -/

variable (E) in
/-- **Claim 15.17(a),(b) across windows, original row radius** (Bamler III, `Cl_rrm_conv_pt` (a),
l.4797, and `Cl_rrm_RRstar_conv` (a),(b), l.4777–4791). Along every strict subsequence `κ` of a
limit-row slab limit, if one window family converging to `z` has radii `r_Rm` of the original
rows tending to `v`, then on every window `(a', 0)` of every far tail, along every family
converging within the window to `z`, the radii tend to `v`. Proved over
`Thm1528WindowStarCompareStatement` (`thm1528WindowCompare_of_starCompare`). -/
def Thm1528WindowCompareStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → SelbrCompare Z φ R C (selbrRowRadius Z)

variable (E) in
/-- **Child: `Cl_rrm_RRstar_conv` (b) across windows, original row radius** (Bamler III,
l.4778–4791). Along every strict subsequence `κ` of a limit-row slab limit, if a window family
`X` converges to `z` on a window `(a, 0)` of a far tail, `X none` lies in the smooth-convergence
set `ℛ*` of that window, and the radii `r_Rm` of the original rows along `X` tend to `v`, then on
every window `(a', 0)` of every far tail, along every family converging within the window to
`z`, the radii tend to `v`.

*Why true.* Let `X'` converge to `z` on the window `(a', 0)` of the tail `M'`. Read `X` and `X'`
on the common window `(max a a', 0)` of a common far tail: the windows only shorten the past, so
both still converge to `z`, and `z` is still in `ℛ*` there (Definition 9.20 is local in time
around `t(z) > max a a'`). At a point of `ℛ*` the uniform chart clause of Lemma 9.23
(`lemma923_chart_uniform_bounded`) gives, along a further subsequence of every subsequence,
convergence charts whose maps are eventually `2`-Lipschitz, and the row charts keep their points
of the row manifold on time windows (the time independence of the slice transitions of an
`H_n`-concentrated row flow, as in `NoncollapsedRFLimit.row_chart_worldline`); so the row
distance at the time of `X` tends to `0` (`tendsto_edist_of_worldline`), and the time gap tends
to `0`. The row metric of the window row at time `s` is `g_{T + s}` of the original row, and
`r_Rm` is `1`-Lipschitz in space with `|∂_t r_Rm²| ≤ C(n)`
(`curvatureRadius_liminf_limsup_eq_of_tendsto`, any domain), so both families have the same
`liminf` and `limsup` of radii. This is `noncollapsedRFLimitTdrrmUnique` on the window rows;
it cannot be instantiated here (C's setting is `NoncollapsedRFLimit`, universe `0`, rows over
`𝓡 n`). -/
def Thm1528WindowStarCompareStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → SelbrStarCompare Z φ R C (selbrRowRadius Z)

/-- **`Thm1528WindowCompareStatement` over the star comparison** (`selbrCompare_of_starCompare`,
with the proved chart realization). -/
theorem thm1528WindowCompare_of_starCompare
    (hst : Thm1528WindowStarCompareStatement.{u} E) :
    Thm1528WindowCompareStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ
  exact selbrCompare_of_starCompare hlim hZ (hst Y Z hlim φ R C hZ)

variable (E) in
/-- **Child: the extension claim of `Lem_tdrrm` on one window, original row radius** (Bamler III
l.4815 and l.4834–4860). There is a countable `Q ⊆ R` such that along every strict subsequence
`κ` with hereditary window values on `Q`, every point `z` of negative time is the limit of one
window family whose radii `r_Rm` of the original rows converge along `κ`.

*Why true.* Take `Q` countable and dense in the regular part `ℛ` of `R` (`ℛ` is second countable,
as in `exists_countable_dense_regularPart`); it serves every window, since at window times the
regular part of the window limit is that of `R` (`limitRowWindowPoint_mem_regularPart`). On the
window `(t(z) - 1, 0)` of a far tail (`exists_setting_restrict`) this is Lane C's extension
claim (`noncollapsedRFLimitTdrrmExtension_of_children`) for the window rows: at `z ∈ ℛ*(κ)` the
radius modulus (l.4836–4846) against a nearby `q ∈ Q`, whose hereditary value is the window
value, gives `limsup ≤ liminf + ε`; off `ℛ*(κ)` the value is `0`, by `SYNConvParabNbhd`
(l.4848–4859) and `Cl_rrm_RRstar_conv` (a). The family is any window family converging to `z`
(`exists_pointConvergesWithin_of_full_times`). C's statement cannot be instantiated here: it is
stated for `NoncollapsedRFLimit` (universe `0`, rows over `𝓡 n` with open domains), not for
limit rows. -/
def Thm1528WindowFamilyExtensionStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → SelbrFamilyExtension Z φ R C (selbrRowRadius Z)

/-! ## Headlines for the original row radius -/

/-- **`Thm1528WindowPointSelectionStatement` over the window comparison.** -/
theorem thm1528WindowPointSelection_of_compare
    (hcmp : Thm1528WindowCompareStatement.{u} E) :
    Thm1528WindowPointSelectionStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ
  exact selbrPointSelection_of_compare hlim hZ _ (hcmp Y Z hlim φ R C hZ)

/-- **`Thm1528WindowExtensionStatement` over the window comparison and the single-family
extension.** -/
theorem thm1528WindowExtension_of_children
    (hcmp : Thm1528WindowCompareStatement.{u} E)
    (hext : Thm1528WindowFamilyExtensionStatement.{u} E) :
    Thm1528WindowExtensionStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ
  exact selbrExtension_of_compare _ (hcmp Y Z hlim φ R C hZ) (hext Y Z hlim φ R C hZ)

/-- **`Thm1528WindowPointSelectionStatement` over the star comparison.** -/
theorem thm1528WindowPointSelection_of_starCompare
    (hst : Thm1528WindowStarCompareStatement.{u} E) :
    Thm1528WindowPointSelectionStatement.{u} E :=
  thm1528WindowPointSelection_of_compare (thm1528WindowCompare_of_starCompare hst)

/-- **`Thm1528WindowExtensionStatement` over the star comparison and the single-family
extension.** -/
theorem thm1528WindowExtension_of_starCompare
    (hst : Thm1528WindowStarCompareStatement.{u} E)
    (hext : Thm1528WindowFamilyExtensionStatement.{u} E) :
    Thm1528WindowExtensionStatement.{u} E :=
  thm1528WindowExtension_of_children (thm1528WindowCompare_of_starCompare hst) hext

/-- **`Thm1528RadiusSelectionStatement` over the star comparison and the single-family
extension** (`thm1528RadiusSelection_of_children`). -/
theorem thm1528RadiusSelection_of_windowChildren
    (hst : Thm1528WindowStarCompareStatement.{u} E)
    (hext : Thm1528WindowFamilyExtensionStatement.{u} E) :
    Thm1528RadiusSelectionStatement.{u} E :=
  thm1528RadiusSelection_of_children (thm1528WindowPointSelection_of_starCompare hst)
    (thm1528WindowExtension_of_starCompare hst hext)

/-! ## The children and headlines for the slab radius -/

variable (E) in
/-- **Child: Claim 15.17(a),(b) across windows, slab radius.** As
`Thm1528WindowCompareStatement`, for the radius `r_Rm` of the window rows on their own slabs
`[shiftStart, 0]` (`selbrSlabRadius`).

*Why true.* The argument of `Thm1528WindowCompareStatement`. The slab radius is `r_Rm` of the
translated row solution on `[shiftStart, 0]`, a Ricci flow solution on an order-connected
domain, so `curvatureRadius_liminf_limsup_eq_of_tendsto` applies to it. It is at least the full
radius, and at a time `t < 0` a slab radius `> c` gives a full radius `≥ min(c, √(-t)/2)` once
`shiftStart < t - c²` (the slab starts tend to `-∞`), so a positive `liminf` of slab radii puts
the limit in `ℛ*` as for the full radius. -/
def Thm1560WindowCompareStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → SelbrCompare Z φ R C (selbrSlabRadius Z R)

variable (E) in
/-- **Child: the extension claim of `Lem_tdrrm` on one window, slab radius.** As
`Thm1528WindowFamilyExtensionStatement`, for `selbrSlabRadius`.

*Why true.* The argument of `Thm1528WindowFamilyExtensionStatement`, with the Lipschitz and
time-derivative bounds and the comparison with the full radius noted at
`Thm1560WindowCompareStatement`. -/
def Thm1560WindowFamilyExtensionStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → SelbrFamilyExtension Z φ R C (selbrSlabRadius Z R)

/-- **`Thm1560WindowPointSelectionStatement` over the window comparison.** -/
theorem thm1560WindowPointSelection_of_compare
    (hcmp : Thm1560WindowCompareStatement.{u} E) :
    Thm1560WindowPointSelectionStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ
  exact selbrPointSelection_of_compare hlim hZ _ (hcmp Y Z hlim φ R C hZ)

/-- **`Thm1560WindowExtensionStatement` over the window comparison and the single-family
extension.** -/
theorem thm1560WindowExtension_of_children
    (hcmp : Thm1560WindowCompareStatement.{u} E)
    (hext : Thm1560WindowFamilyExtensionStatement.{u} E) :
    Thm1560WindowExtensionStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ
  exact selbrExtension_of_compare _ (hcmp Y Z hlim φ R C hZ) (hext Y Z hlim φ R C hZ)

/-- **`Thm1560WindowRadiusStatement` over the window comparison and the single-family
extension** (`thm1560WindowRadius_of_children`). -/
theorem thm1560WindowRadius_of_windowChildren
    (hcmp : Thm1560WindowCompareStatement.{u} E)
    (hext : Thm1560WindowFamilyExtensionStatement.{u} E) :
    Thm1560WindowRadiusStatement.{u} E :=
  thm1560WindowRadius_of_children (thm1560WindowPointSelection_of_compare hcmp)
    (thm1560WindowExtension_of_children hcmp hext)

end RicciFlow.Bamler.Structure
