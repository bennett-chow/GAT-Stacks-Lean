/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RegularPartEngineRow
import RicciFlow.Bamler.Structure.RegularPartSmoothSetAe

/-! # The smooth-convergence setting of a limit-row slab limit on an open window

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Subsection `subsec_setup_limit` and
`Cor_RRstar_RR` (line 5264); Bamler II (Inventiones 2023), Section 9.4, standing assumptions
`Setting`.

This is the limit-row form of `IsBadRowSlabLimit.exists_setting_restrict`
(`BadRowSlabSetting.lean`), with the same proof: it never used the splitting or badness
fields of a bad row. For an `𝔽`-limit `IsLimitRowSlabLimit Z φ R C` of limit rows with
tolerances tending to zero and a window `Ioo a 0`, `a < 0`, a tail of the sequence restricted
to the window satisfies `Setting`.

* `LimitRow.slabPair_isFullyDefinedOn`, `LimitRow.slabPair_compactnessBounds`,
  `LimitRow.slabPair_isIntrinsic`, `LimitRow.shiftStart_tendsto_atBot`: the row facts;
* `limitRowFamily`, `limitRowTail`, `limitRowWindow`, `limitRowWindowCorrespondence`,
  `limitRowWindowPoint`: the window data;
* `IsLimitRowSlabLimit.exists_setting_restrict`: the setting on every far enough tail;
* `limitRowWindow_nontrivial`: the window time domains are nontrivial;
* `limitRowWindowPoint_mem_regularPart`: regular points of `R` at window times are regular
  points of the window limit flow.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open scoped Topology ENNReal NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace LimitRow

variable {Y : ℝ}

/-- Limit rows with tolerances tending to zero have translated slab starts tending to `-∞`. -/
theorem shiftStart_tendsto_atBot (Z : ℕ → LimitRow.{u} E Y)
    (hlim : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0)) :
    Tendsto (fun i => (Z i).shiftStart) atTop atBot := by
  have hpos : Tendsto (fun i => (Z i).tolerance) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hlim, Eventually.of_forall fun i => (Z i).tolerance_mem.1⟩
  have hinv : Tendsto (fun i => -((Z i).tolerance)⁻¹) atTop atBot :=
    tendsto_neg_atTop_atBot.comp hpos.inv_tendsto_nhdsGT_zero
  refine hinv.congr fun i => ?_
  simp only [LimitRow.shiftStart, splittingStart, one_pow, mul_one, zero_sub]

variable [NeZero (Module.finrank ℝ E)]

/-- The row pair is defined at every time of its slab. -/
theorem slabPair_isFullyDefinedOn (Z : LimitRow.{u} E Y) :
    Z.slabPair.IsFullyDefinedOn (Icc Z.shiftStart 0) :=
  MetricFlowPair.isFullyDefinedOn_ofConjugateHeatFlowSupport _ subset_rfl

/-- The row flow is `H_n`-concentrated. -/
theorem slabFlow_isHConcentrated (Z : LimitRow.{u} E Y) :
    Z.slabFlow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)) :=
  isHConcentrated_metricFlowOfRicciFlowOn _ _ _

/-- The row pair satisfies Bamler III, Definition 7.1, with `V = 0` and `H_n`. -/
theorem slabPair_compactnessBounds (Z : LimitRow.{u} E Y) {J : Set ℝ}
    (hJ : J ⊆ Icc Z.shiftStart 0) {b : ℝ → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hb : ∀ δ ∈ Ioc (0 : ℝ) 1, b δ ≤ 1) :
    Z.slabPair.CompactnessBounds J (bamlerHn (Module.finrank ℝ E)) 0 b r :=
  MetricFlowPair.compactnessBounds_ofConjugateHeatFlowSupport_conjugateHeatKernelOfGreatest
    _ _ hJ Z.slabFlow_isHConcentrated hr hb

/-- The slab pair of a limit row is intrinsic, including its singleton pole slice. -/
theorem slabPair_isIntrinsic (Z : LimitRow.{u} E Y) : Z.slabPair.flow.IsIntrinsic := by
  change (MetricFlowPair.ofConjugateHeatFlowSupport
    ((metricFlowOfRicciFlowOn ordConnected_Icc Z.shift_isRicciFlowOn
      Z.shift_isEvolvingHeatKernelOn).conjugateHeatKernelOfGreatest Z.isGreatest_slab
        (show Z.M from Z.p))).flow.IsIntrinsic
  exact isIntrinsic_superRicciFlowHeatKernelPair ordConnected_Icc _ _ _ Z.isGreatest_slab Z.p

end LimitRow

/-! ## The window data -/

/-- The family `ℕ ∪ {∞}` of a limit-row slab limit. -/
abbrev limitRowFamily [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    (Z : ℕ → LimitRow.{u} E Y) (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ))) :
    ∀ o : Option ℕ, MetricFlowPair.{u} (o.elim (Iic (0 : ℝ))
      (fun k => Icc (Z (φ k)).shiftStart 0)) :=
  varyingFamily (I := fun k => Icc (Z (φ k)).shiftStart 0) (fun k => (Z (φ k)).slabPair) R

/-- The tail `k ↦ k + M` of the family of a limit-row slab limit. -/
abbrev limitRowTail [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    (Z : ℕ → LimitRow.{u} E Y) (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (M : ℕ) (o : Option ℕ) :
    MetricFlowPair.{u} ((o.map (fun k => k + M)).elim (Iic (0 : ℝ))
      (fun k => Icc (Z (φ k)).shiftStart 0)) :=
  limitRowFamily Z φ R (o.map (fun k => k + M))

/-- The tail pairs restricted to the window `Ioo a 0`. -/
abbrev limitRowWindow [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    (Z : ℕ → LimitRow.{u} E Y) (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (M : ℕ) (a : ℝ) (o : Option ℕ) :
    MetricFlowPair.{u} ((o.map (fun k => k + M)).elim (Iic (0 : ℝ))
      (fun k => Icc (Z (φ k)).shiftStart 0) ∩ Ioo a 0) :=
  (limitRowTail Z φ R M o).restrict (inter_subset_left : _ ∩ Ioo a 0 ⊆ _)

/-- The tail correspondence restricted to the window `Ioo a 0`. -/
abbrev limitRowWindowCorrespondence [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    (Z : ℕ → LimitRow.{u} E Y) (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))) (M : ℕ) (a : ℝ) :
    MetricFlow.Correspondence.{u, u} (fun o => (limitRowWindow Z φ R M a o).flow)
      (Iic (0 : ℝ) ∩ Ioo a 0) :=
  restrictIndexedCorrespondence (limitRowTail Z φ R M)
    (C.reindex (Option.map (fun k => k + M))) (Ioo a 0)

/-- A point of the limit `R` at a window time, as a point of the window limit flow. -/
def limitRowWindowPoint [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    (Z : ℕ → LimitRow.{u} E Y) (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (M : ℕ) (a : ℝ) {s : ℝ} (hs : s ∈ R.times) (hsw : s ∈ Ioo a 0)
    (y : R.flow.Slice ⟨s, hs⟩) : (limitRowWindow Z φ R M a none).flow.SpaceTime :=
  ⟨⟨s, ⟨⟨hsw.2.le, hsw⟩, hs⟩⟩, y⟩

/-! ## The setting adapter -/

/-- **The setting adapter for limit-row slab limits.** For every `𝔽`-limit `(φ, R, C)` of
limit rows with tolerances tending to zero and every `a` there is `N` such that for every
tail `M ≥ N` every slab of the tail starts below `a`, and the tail pairs and correspondence
restricted to `Ioo a 0` satisfy `Setting` of Paper II, Section 9.4, with `J = ∅ ∩ Ioo a 0`
and `H_n`. -/
theorem IsLimitRowSlabLimit.exists_setting_restrict [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} (hlim : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0))
    {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))}
    (hZ : IsLimitRowSlabLimit Z φ R C) (a : ℝ) :
    ∃ N : ℕ, ∀ M : ℕ, N ≤ M →
      (∀ k, (Z (φ (k + M))).shiftStart < a) ∧
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) := by
  obtain ⟨hφ, -, -, hRb, -, -, -, hconv⟩ := hZ
  have hstart : Tendsto (fun k => (Z (φ k)).shiftStart) atTop atBot :=
    (LimitRow.shiftStart_tendsto_atBot Z hlim).comp hφ.tendsto_atTop
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hstart.eventually (eventually_lt_atBot a))
  refine ⟨N, fun M hM => ?_⟩
  have hlt (k : ℕ) : (Z (φ (k + M))).shiftStart < a := hN _ (by omega)
  have hκ : StrictMono (fun k : ℕ => k + M) := fun _ _ h => Nat.add_lt_add_right h M
  have hfull (o : Option ℕ) : (limitRowTail Z φ R M o).IsFullyDefinedOn
      ((o.map (fun k => k + M)).elim (Iic (0 : ℝ)) (fun k => Icc (Z (φ k)).shiftStart 0)) := by
    cases o with
    | none => exact (hRb (Iic 0) subset_rfl).fully
    | some k => exact (Z (φ (k + M))).slabPair_isFullyDefinedOn
  have hconc (o : Option ℕ) :
      (limitRowTail Z φ R M o).flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)) := by
    cases o with
    | none => exact (hRb (Iic 0) subset_rfl).concentrated
    | some k =>
      exact ((Z (φ (k + M))).slabPair_compactnessBounds (b := fun _ => 1) subset_rfl
        zero_le_one (fun _ _ => le_rfl)).concentrated
  refine ⟨hlt, ?_⟩
  refine {
    ordConnected := ?_
    fullyDefined := fun o t ht => ⟨ht, hfull o ht.1⟩
    almostAlwaysIntrinsic := fun k =>
      ((Z (φ (k + M))).slabPair_isIntrinsic.isAlmostAlwaysIntrinsic).restrict
        inter_subset_right
    hConcentrated := fun o =>
      MetricFlow.IsHConcentrated.restrict _ (hconc o) inter_subset_right
    leftOpen := ?_
    ambient := rfl
    converges := (hconv.comp_strictMono hκ).restrict (Ioo a 0)
    terminal := ?_ }
  · intro o
    cases o with
    | none => exact ordConnected_Iic.inter ordConnected_Ioo
    | some k => exact ordConnected_Icc.inter ordConnected_Ioo
  · intro o t ht
    have h1 : a < t := ht.2.1
    have h2 : t < 0 := ht.2.2
    refine ⟨(a + t) / 2, ⟨?_, by linarith, by linarith⟩, by linarith⟩
    cases o with
    | none => exact show (a + t) / 2 ≤ 0 by linarith
    | some k =>
      exact show (Z (φ (k + M))).shiftStart ≤ (a + t) / 2 ∧ (a + t) / 2 ≤ 0 from
        ⟨by linarith [hlt k], by linarith⟩
  · intro tm htm
    exfalso
    have h1 : a < tm := htm.1.2.1
    have h2 : tm < 0 := htm.1.2.2
    have hmem : tm / 2 ∈ Iic (0 : ℝ) ∩ Ioo a 0 :=
      ⟨show tm / 2 ≤ 0 by linarith, by linarith, by linarith⟩
    have h3 : tm / 2 ≤ tm := htm.2 hmem
    linarith

/-- In a window setting the time domains are nontrivial. -/
theorem limitRowWindow_nontrivial [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {a : ℝ} (ha : a < 0) {M : ℕ} (hlt : ∀ k, (Z (φ (k + M))).shiftStart < a) {A J : Set ℝ}
    {H : ℝ≥0} {C' : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowWindow Z φ R M a o).flow) A}
    (hS : Setting (limitRowWindow Z φ R M a) C' J H) (o : Option ℕ) :
    (limitRowWindow Z φ R M a o).times.Nontrivial := by
  refine hS.nontrivial_times o ⟨a / 2, hS.fullyDefined o ⟨?_, by linarith, by linarith⟩⟩
  cases o with
  | none => exact show a / 2 ≤ 0 by linarith
  | some k =>
    exact show (Z (φ (k + M))).shiftStart ≤ a / 2 ∧ a / 2 ≤ 0 from
      ⟨by linarith [hlt k], by linarith⟩

/-- **Regular points of `R` at window times are regular in the window flow**
(`isRegularPoint_restrict_iff`). -/
theorem limitRowWindowPoint_mem_regularPart [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    (Z : ℕ → LimitRow.{u} E Y) (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (hR : R.times = Iic 0) (M : ℕ) (a : ℝ) {s : ℝ} (hs : s ∈ R.times) (hsw : s ∈ Ioo a 0)
    (y : R.flow.Slice ⟨s, hs⟩)
    (hy : (⟨⟨s, hs⟩, y⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart) :
    limitRowWindowPoint Z φ R M a hs hsw y ∈ (limitRowWindow Z φ R M a none).flow.regularPart := by
  have hmem : ∀ r : ℝ, r ≤ 0 → r ∈ R.times := fun r h => by rw [hR]; exact h
  have hJ : ((Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times).OrdConnected :=
    (ordConnected_Iic.inter ordConnected_Ioo).inter (by rw [hR]; exact ordConnected_Iic)
  have hopen : IsOpen (Subtype.val ⁻¹' ((Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times) :
      Set R.times) := by
    have he : (Subtype.val ⁻¹' ((Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times) : Set R.times) =
        {t : R.times | a < (t : ℝ)} ∩ {t : R.times | (t : ℝ) < 0} := by
      ext t
      exact ⟨fun h => ⟨h.1.2.1, h.1.2.2⟩,
        fun h => ⟨⟨(show (t : ℝ) < 0 from h.2).le, h.1, h.2⟩, t.2⟩⟩
    rw [he]
    exact (isOpen_lt continuous_const continuous_subtype_val).inter
      (isOpen_lt continuous_subtype_val continuous_const)
  have hleft : ∀ t : ((Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times : Set ℝ),
      IsLeftAccumulationTime ((Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times) t := by
    intro t
    have h1 : a < (t : ℝ) := t.2.1.2.1
    have h2 : (t : ℝ) < 0 := t.2.1.2.2
    refine isLeftAccumulationTime_of_ordConnected hJ t ⟨⟨(a + t) / 2, ⟨⟨?_, ?_, ?_⟩, ?_⟩⟩, ?_⟩
    · exact show (a + t) / 2 ≤ 0 by linarith
    · linarith
    · linarith
    · exact hmem _ (by linarith)
    · exact show (a + t) / 2 < (t : ℝ) by linarith
  exact (isRegularPoint_restrict_iff (F := R.flow) inter_subset_right hJ hopen hleft
    (limitRowWindowPoint Z φ R M a hs hsw y)).mpr hy

end RicciFlow.Bamler.Structure
