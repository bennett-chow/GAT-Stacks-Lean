/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoGoodRegionChildren
import RicciFlow.Bamler.Structure.BadRowSlabSettingTransfer
import RicciFlow.Bamler.MetricFlow.SmoothConvergence
import RicciFlow.Bamler.MetricFlow.SmoothConvergenceRestriction
import RicciFlow.Bamler.MetricFlow.SmoothFlowIntrinsic
import RicciFlow.Bamler.MetricFlow.PointConvergenceTail
import RicciFlow.Bamler.MetricFlow.ChangeOfBasepointCompact

/-! # The smooth-convergence setting of a bad-row slab limit on an open window

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, line 5895 (proof of
`Prop_eps_reg_codim_2`): the smooth convergence on the regular part of the
`𝔽`-limit of the bad rows is used at times strictly below the top. Paper II
(Inventiones 2023), Section 9.4, gives it in its standing assumptions `Setting`.

An `𝔽`-limit of bad rows `IsBadRowSlabLimit X φ R C` is over `Iic 0`, its stages are
over the closed slabs `Icc shiftStart 0`, and its convergence has empty time-wise set.
This is not a `Setting`: the slabs have a least time (`leftOpen`), and `Iic 0` has a
greatest time outside `∅` (`terminal`). For a fixed `a < 0` we

* discard a finite prefix `(· + M)` so that every slab starts below `a`
  (`shiftStart_tendsto_atBot`);
* restrict the pairs and the correspondence to the open window `Ioo a 0`
  (`restrictIndexedCorrespondence`). On the window every interval is `Ioo a 0`, left
  open and without greatest element, so `terminal` is vacuous with `J = ∅`;
* get intrinsicness of the stages from `isIntrinsic_superRicciFlowHeatKernelPair`.

The result `IsBadRowSlabLimit.exists_setting_restrict` also transfers point
convergence in `C` with times in the window to the restricted correspondence, the
form of the hypothesis `hconv` of `thm924` and of the chart convergence of
`thm921_atlas_of_setting`. The window has no greatest time, so `thm924`'s `htop` holds
at `s = t / 2` for every window time `t` (`badRowTail_restrict_htop`).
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

/-- The family `ℕ ∪ {∞}` of a bad-row slab limit: the slab pairs of the rows `X (φ k)`
and the limit pair `R`. -/
abbrev badRowFamily [NeZero (Module.finrank ℝ E)] {n : ℕ} {Y : ℝ}
    (X : ℕ → CodimTwoBadRowGen.{u} E n Y) (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ))) :
    ∀ o : Option ℕ, MetricFlowPair.{u} (o.elim (Iic (0 : ℝ))
      (fun k => Icc (X (φ k)).shiftStart 0)) :=
  varyingFamily (I := fun k => Icc (X (φ k)).shiftStart 0) (fun k => (X (φ k)).slabPair) R

/-- The tail `k ↦ k + M` of the family of a bad-row slab limit. -/
abbrev badRowTail [NeZero (Module.finrank ℝ E)] {n : ℕ} {Y : ℝ}
    (X : ℕ → CodimTwoBadRowGen.{u} E n Y) (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (M : ℕ) (o : Option ℕ) :
    MetricFlowPair.{u} ((o.map (fun k => k + M)).elim (Iic (0 : ℝ))
      (fun k => Icc (X (φ k)).shiftStart 0)) :=
  badRowFamily X φ R (o.map (fun k => k + M))

variable (E) in
/-- **The setting adapter for bad-row slab limits.** For every `𝔽`-limit `(φ, R, C)` of
bad rows with tolerances tending to zero and every `a < 0` there is `N` such that for
every tail `M ≥ N`:

1. every slab of the tail starts below `a`;
2. the tail pairs and correspondence restricted to `Ioo a 0` satisfy the standing
   assumptions `Setting` of Paper II, Section 9.4, with `J = ∅ ∩ Ioo a 0` and `H_n`;
3. point convergence in `C` (along the whole sequence, retained set `∅`) of points whose
   tail times lie in `Ioo a 0` gives point convergence of the tail points in the
   restricted correspondence. -/
def BadRowSlabSettingStatement (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (X : ℕ → CodimTwoBadRowGen.{u} E n Y),
    Tendsto (fun i => (X i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u}
        (fun o => (varyingFamily (I := fun k => Icc (X (φ k)).shiftStart 0)
          (fun k => (X (φ k)).slabPair) R o).flow) (Iic (0 : ℝ))),
      IsBadRowSlabLimit X φ R C → ∀ a : ℝ, a < 0 → ∃ N : ℕ, ∀ M : ℕ, N ≤ M →
        (∀ k, (X (φ (k + M))).shiftStart < a) ∧
        Setting (fun o => (badRowTail X φ R M o).restrict (inter_subset_left : _ ∩ Ioo a 0 ⊆ _))
          (restrictIndexedCorrespondence (badRowTail X φ R M)
            (C.reindex (Option.map (fun k => k + M))) (Ioo a 0))
          (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) ∧
        ∀ (t : ∀ o, (badRowFamily X φ R o).times)
          (x : ∀ o, (badRowFamily X φ R o).flow.Slice (t o))
          (ht : ∀ o : Option ℕ, (t (o.map (fun k => k + M)) : ℝ) ∈ Ioo a 0),
          C.PointConvergesWithin t x ∅ →
          (restrictIndexedCorrespondence (badRowTail X φ R M)
              (C.reindex (Option.map (fun k => k + M))) (Ioo a 0)).PointConvergesWithin
            (fun o : Option ℕ => ⟨t (o.map (fun k => k + M)),
              ⟨⟨(badRowFamily X φ R _).subset (t _).2, ht o⟩, (t _).2⟩⟩)
            (fun o : Option ℕ => x (o.map (fun k => k + M))) (∅ ∩ Ioo a 0)

/-- The slab pair of a bad row is intrinsic, including its singleton pole slice. -/
theorem CodimTwoBadRowGen.slabPair_isIntrinsic [NeZero (Module.finrank ℝ E)] {n : ℕ} {Y : ℝ}
    (Z : CodimTwoBadRowGen.{u} E n Y) : Z.slabPair.flow.IsIntrinsic := by
  change (MetricFlowPair.ofConjugateHeatFlowSupport
    ((metricFlowOfRicciFlowOn ordConnected_Icc Z.shift_isRicciFlowOn
      Z.shift_isEvolvingHeatKernelOn).conjugateHeatKernelOfGreatest Z.isGreatest_slab
        (show Z.M from Z.p))).flow.IsIntrinsic
  exact isIntrinsic_superRicciFlowHeatKernelPair ordConnected_Icc _ _ _ Z.isGreatest_slab Z.p

/-- **The setting adapter for bad-row slab limits** (`BadRowSlabSettingStatement`). -/
theorem IsBadRowSlabLimit.exists_setting_restrict (n : ℕ) :
    BadRowSlabSettingStatement.{u} E n := by
  intro _ Y X hlim φ R C hX a ha
  obtain ⟨hφ, -, -, hRb, -, -, -, hconv⟩ := hX
  have hstart : Tendsto (fun k => (X (φ k)).shiftStart) atTop atBot :=
    (CodimTwoBadRowGen.shiftStart_tendsto_atBot X hlim).comp hφ.tendsto_atTop
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hstart.eventually (eventually_lt_atBot a))
  refine ⟨N, fun M hM => ?_⟩
  have hlt (k : ℕ) : (X (φ (k + M))).shiftStart < a := hN _ (by omega)
  have hκ : StrictMono (fun k : ℕ => k + M) := fun _ _ h => Nat.add_lt_add_right h M
  have hfull (o : Option ℕ) : (badRowTail X φ R M o).IsFullyDefinedOn
      ((o.map (fun k => k + M)).elim (Iic (0 : ℝ)) (fun k => Icc (X (φ k)).shiftStart 0)) := by
    cases o with
    | none => exact (hRb (Iic 0) subset_rfl).fully
    | some k => exact (X (φ (k + M))).slabPair_isFullyDefinedOn
  have hconc (o : Option ℕ) :
      (badRowTail X φ R M o).flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)) := by
    cases o with
    | none => exact (hRb (Iic 0) subset_rfl).concentrated
    | some k =>
      exact ((X (φ (k + M))).slabPair_compactnessBounds (b := fun _ => 1) subset_rfl
        zero_le_one (fun _ _ => le_rfl)).concentrated
  refine ⟨hlt, ?_, ?_⟩
  · refine {
      ordConnected := ?_
      fullyDefined := fun o t ht => ⟨ht, hfull o ht.1⟩
      almostAlwaysIntrinsic := fun k =>
        ((X (φ (k + M))).slabPair_isIntrinsic.isAlmostAlwaysIntrinsic).restrict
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
        exact show (X (φ (k + M))).shiftStart ≤ (a + t) / 2 ∧ (a + t) / 2 ≤ 0 from
          ⟨by linarith [hlt k], by linarith⟩
    · intro tm htm
      exfalso
      have h1 : a < tm := htm.1.2.1
      have h2 : tm < 0 := htm.1.2.2
      have hmem : tm / 2 ∈ Iic (0 : ℝ) ∩ Ioo a 0 :=
        ⟨show tm / 2 ≤ 0 by linarith, by linarith, by linarith⟩
      have h3 : tm / 2 ≤ tm := htm.2 hmem
      linarith
  · intro t x ht hx
    exact restrictCorrespondence_pointConvergesWithin_of_mem (badRowTail X φ R M)
      (C.reindex (Option.map (fun k => k + M))) (Ioo a 0)
      (fun o => t (o.map (fun k => k + M))) ht (fun o => x (o.map (fun k => k + M))) ∅
      ((MetricFlow.Correspondence.pointConvergesWithin_reindex_add_iff C t x M).mpr hx)

end RicciFlow.Bamler.Structure
