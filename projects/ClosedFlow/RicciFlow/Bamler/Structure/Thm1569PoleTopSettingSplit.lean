/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1569PoleNashConvergenceSplit
import RicciFlow.Bamler.MetricFlow.SingletonTerminalConvergence
import RicciFlow.Bamler.MetricFlow.PointApproximationFullTimes
import RicciFlow.Bamler.MetricFlow.PointConvergenceCongr
import RicciFlow.Bamler.MetricFlow.SmoothConvergenceRestriction
import RicciFlow.Bamler.MetricFlow.PairConvergenceRestriction
import RicciFlow.Bamler.MetricFlow.ChangeOfBasepointCompact
import RicciFlow.Bamler.MetricFlow.ConjugateSupportPair
import RicciFlow.Topology.MetricSpace.LengthSpace

/-! # The closed-top window setting of Theorem 15.69

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, the setup of Subsection 15.1
(l.4483–4487: `𝒳` over `I_∞ = (-T_∞, 0]` with `𝒳_0 = {x_∞}`) read in the standing assumptions
`Setting` of Bamler II §9.4, whose terminal clause asks for time-wise convergence at
`t_max = 0`.

This file proves `Thm1569PoleTopSettingStatement` (`Thm1569PoleNashConvergenceSplit.lean`).

## Proof

Take the tail `M` of the setting adapter `IsLimitRowSlabLimit.exists_setting_restrict`, so all
slabs of the tail start below `a`. Restrict the tail correspondence to `Ioc a 0`
(`ConvergesWithinOnCompacts.restrict`). At time `0` every slice is a singleton: the rows are the
support pairs of the pole kernels (`hasSingletonSlice_ofConjugateHeatFlowSupport_…`), and the
limit has `R.HasSingletonSlice 0`. Bamler II, Lemma 5.8 (`Correspondence.insertPoint`) replaces the
ambient slice at `0` by one point and maps every singleton slice to it; convergence on compact
intervals persists with `0` retained (`ConvergesWithinOnCompacts.insertPoint`). This is the
modification of `C` at the null time `0`. The remaining `Setting` clauses are those of the window
adapter with `Ioo a 0` replaced by `Ioc a 0`; the terminal flows are intrinsic at `0` since a
singleton is a length space.

Point convergence at time `0` follows from `exists_pointConvergesWithin_of_full_times` at the
limit point: the approximating points are eventually at time `0`, hence equal to the given ones
(singleton slices), and `PointConvergesWithin.congr_eventually` concludes.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open scoped Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The closed-top window setting of Theorem 15.69.** For every `a < 0` there are a tail `M`
with all slabs starting below `a` and a correspondence on `(a, 0]` (the given one, with the
ambient slice at the null time `0` replaced by one point) satisfying `Setting` with `J = {0}`,
within which the points at time `0` converge. -/
theorem thm1569PoleTopSetting : Thm1569PoleTopSettingStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ _hW a ha
  obtain ⟨M, hM⟩ := hZ.exists_setting_restrict hlim a
  obtain ⟨hlt, -⟩ := hM M le_rfl
  refine ⟨M, hlt, ?_⟩
  obtain ⟨-, hRt, -, hRb, hsing, -, -, hconv⟩ := hZ
  have hκ : StrictMono (fun k : ℕ => k + M) := fun _ _ h => Nat.add_lt_add_right h M
  let C₀ := restrictIndexedCorrespondence (limitRowTail Z φ R M)
    (C.reindex (Option.map (fun k => k + M))) (Ioc a 0)
  have hconv₀ : ConvergesWithinOnCompacts (limitRowTopWindow Z φ R M a) C₀ (∅ ∩ Ioc a 0) :=
    (hconv.comp_strictMono hκ).restrict (Ioc a 0)
  have h0A : (0 : ℝ) ∈ Iic (0 : ℝ) ∩ Ioc a 0 := ⟨show (0 : ℝ) ≤ 0 from le_rfl, ha, le_rfl⟩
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
  have hI : ∀ o, (0 : ℝ) ∈ (limitRowTopWindow Z φ R M a o).times := by
    intro o
    cases o with
    | none => exact ⟨h0A, hfull none (show (0 : ℝ) ≤ 0 from le_rfl)⟩
    | some k =>
      exact ⟨⟨(Z (φ (k + M))).isGreatest_slab.1, ha, le_rfl⟩,
        hfull (some k) (Z (φ (k + M))).isGreatest_slab.1⟩
  have hsub : ∀ o, Subsingleton ((limitRowTopWindow Z φ R M a o).flow.Slice ⟨0, hI o⟩) := by
    intro o
    cases o with
    | none =>
      obtain ⟨_, hs⟩ := hsing
      exact hs
    | some k =>
      obtain ⟨_, hs⟩ :=
        MetricFlowPair.hasSingletonSlice_ofConjugateHeatFlowSupport_conjugateHeatKernelOfGreatest
          (F := (Z (φ (k + M))).slabFlow) (Z (φ (k + M))).isGreatest_slab
          (show (Z (φ (k + M))).slabFlow.Slice ⟨0, (Z (φ (k + M))).isGreatest_slab.1⟩ from
            (Z (φ (k + M))).p)
      exact hs
  let C' := C₀.insertPoint 0 subset_rfl h0A hI hsub
  have hconv' : ConvergesWithinOnCompacts (limitRowTopWindow Z φ R M a) C' {0} := by
    have h := ConvergesWithinOnCompacts.insertPoint (limitRowTopWindow Z φ R M a) C₀ 0 h0A hI
      hsub hconv₀
    simpa only [empty_inter, insert_empty_eq] using h
  have hS : Setting (limitRowTopWindow Z φ R M a) C' {0} (bamlerHn (Module.finrank ℝ E)) := {
    ordConnected := by
      intro o
      cases o with
      | none => exact ordConnected_Iic.inter ordConnected_Ioc
      | some k => exact ordConnected_Icc.inter ordConnected_Ioc
    fullyDefined := fun o t ht => ⟨ht, hfull o ht.1⟩
    almostAlwaysIntrinsic := fun k =>
      ((Z (φ (k + M))).slabPair_isIntrinsic.isAlmostAlwaysIntrinsic).restrict
        inter_subset_right
    hConcentrated := fun o =>
      MetricFlow.IsHConcentrated.restrict _ (hconc o) inter_subset_right
    leftOpen := by
      intro o t ht
      have h1 : a < t := ht.2.1
      have h2 : t ≤ 0 := ht.2.2
      refine ⟨(a + t) / 2, ⟨?_, by linarith, by linarith⟩, by linarith⟩
      cases o with
      | none => exact show (a + t) / 2 ≤ 0 by linarith
      | some k =>
        exact show (Z (φ (k + M))).shiftStart ≤ (a + t) / 2 ∧ (a + t) / 2 ≤ 0 from
          ⟨by linarith [hlt k], by linarith⟩
    ambient := rfl
    converges := hconv'
    terminal := by
      intro tm htm
      have h0 : tm = 0 := le_antisymm htm.1.1 (htm.2 h0A)
      subst h0
      refine ⟨mem_singleton _, fun o ho => ?_⟩
      exact @isLengthSpace_of_subsingleton _ _ (hsub o) }
  refine ⟨C', hS, fun X hX => ?_⟩
  have hext : ∀ (o : Option ℕ) (y z : (limitRowTopWindow Z φ R M a o).flow.SpaceTime),
      (y.time : ℝ) = 0 → (z.time : ℝ) = 0 → y = z := by
    intro o y z hy hz
    obtain ⟨⟨ty, hty⟩, py⟩ := y
    obtain ⟨⟨tz, htz⟩, pz⟩ := z
    change ty = 0 at hy
    change tz = 0 at hz
    subst hy
    subst hz
    obtain rfl := @Subsingleton.elim _ (hsub o) py pz
    rfl
  obtain ⟨x, hx0, hxc, htime⟩ := hconv'.exists_pointConvergesWithin_of_full_times
    (hS.ordConnected none) (fun n => hS.fullyDefined (some n)) (fun n => ⟨0, hI (some n)⟩)
    hS.hConcentrated (X none)
  have hev : ∀ᶠ k in atTop, x (some k) = X (some k) := by
    filter_upwards [htime] with k hk
    exact hext _ _ _ (hk.trans (hX none)) (hX (some k))
  exact hxc.congr_eventually hx0 hev

end RicciFlow.Bamler.Structure
