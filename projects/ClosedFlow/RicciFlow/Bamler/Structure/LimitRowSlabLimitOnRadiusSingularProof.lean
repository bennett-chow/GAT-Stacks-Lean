/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowWindowChartRealizationOnProof

/-! # (W4) `r̃_Rm = 0` on `𝒮` on a window of a limit over `(-S, 0]`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: Lemma 15.16(b) (`Lem_tdrrm`(b),
l.4741–4748) and Claim 15.17(a) (`Cl_rrm_conv_pt`, l.4782), in the setting l.4471–4480 with
`I_∞ = (-S, 0]`.

The child (W4) `LimitRowSlabLimitOnRadiusSingularStatement` of
`LimitRowSlabLimitOnStarCoverSplit.lean` is proved here, as the window sibling of the proved
full-slab `thm1528RadiusSingular_of_chartRealization` (`Thm1560WindowNullProof.lean:77`), with
`limitRowWindow`, `IsThm1528Radius`, `Iic 0` and `limitRowWindowChartRealization` replaced by
`limitRowWindowOn`, `IsThm1528RadiusOn`, `Ioc (-S) 0` and the proved
`limitRowWindowChartRealizationOn` (J323).

## Proved here

* `limitRowWindowOn_nontrivial` — the window time domains are nontrivial;
* `limitRowWindowOn_htop` — every limit point of the window lies below a later window time;
* `limitRowWindowPointOn_mem_regularPart_of_window` — a point of `R` at a window time whose
  window point is regular in the window flow is regular in `R` (`isRegularPoint_restrict_iff`;
  `(a, 0)` is open in `(-S, 0]`);
* `limitRowSlabLimitOnRadiusSingular` — (W4);
* `limitRowSlabLimitOnStarCover_of_selection_cover` — (W) over (W2) and (W3) only.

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

/-- In a window setting over `(-S, 0]` the time domains are nontrivial. -/
theorem limitRowWindowOn_nontrivial [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{0} E Y} {φ : ℕ → ℕ} {S : ℝ} {R : MetricFlowPair.{0} (Ioc (-S) 0)}
    {a : ℝ} (hSa : -S < a) (ha : a < 0) {M : ℕ}
    (hlt : ∀ k, (Z (φ (k + M))).shiftStart < a) {A J : Set ℝ} {H : ℝ≥0}
    {C' : MetricFlow.Correspondence.{0, 0} (fun o => (limitRowWindowOn Z φ R M a o).flow) A}
    (hS : Setting (limitRowWindowOn Z φ R M a) C' J H) (o : Option ℕ) :
    (limitRowWindowOn Z φ R M a o).times.Nontrivial := by
  refine hS.nontrivial_times o ⟨a / 2, hS.fullyDefined o ⟨?_, by linarith, by linarith⟩⟩
  cases o with
  | none => exact show a / 2 ∈ Ioc (-S) 0 from ⟨by linarith, by linarith⟩
  | some k =>
    exact show (Z (φ (k + M))).shiftStart ≤ a / 2 ∧ a / 2 ≤ 0 from
      ⟨by linarith [hlt k], by linarith⟩

/-- **`htop` on the window over `(-S, 0]`**: every limit point of the window lies strictly
below a later window time. -/
theorem limitRowWindowOn_htop [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{0} E Y} {φ : ℕ → ℕ} {S : ℝ} {R : MetricFlowPair.{0} (Ioc (-S) 0)}
    {a : ℝ} {M : ℕ} (x : (limitRowWindowOn Z φ R M a none).flow.SpaceTime) :
    ∃ s ∈ Ioc (-S) 0 ∩ Ioo a 0, (x.time : ℝ) < s := by
  have h0 : -S < (x.time : ℝ) := x.time.2.1.1.1
  have h1 : a < (x.time : ℝ) := x.time.2.1.2.1
  have h2 : (x.time : ℝ) < 0 := x.time.2.1.2.2
  exact ⟨(x.time : ℝ) / 2, ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩,
    by linarith⟩

/-- **Regular points of the window flow are regular in `R`** (`isRegularPoint_restrict_iff`;
the window `(a, 0)`, `-S ≤ a`, is open in `R.times = (-S, 0]` and has no first time). -/
theorem limitRowWindowPointOn_mem_regularPart_of_window [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    (Z : ℕ → LimitRow.{0} E Y) (φ : ℕ → ℕ) {S : ℝ} (R : MetricFlowPair.{0} (Ioc (-S) 0))
    (hR : R.times = Ioc (-S) 0) (M : ℕ) {a : ℝ} (hSa : -S ≤ a) {s : ℝ} (hs : s ∈ R.times)
    (hsw : s ∈ Ioo a 0) (y : R.flow.Slice ⟨s, hs⟩)
    (hy : limitRowWindowPointOn Z φ R M a hs hsw y ∈
      (limitRowWindowOn Z φ R M a none).flow.regularPart) :
    (⟨⟨s, hs⟩, y⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart := by
  have hmem : ∀ r : ℝ, -S < r → r ≤ 0 → r ∈ R.times := fun r h1 h2 => by
    rw [hR]; exact ⟨h1, h2⟩
  have hJ : ((Ioc (-S) 0 ∩ Ioo a 0) ∩ R.times).OrdConnected :=
    (ordConnected_Ioc.inter ordConnected_Ioo).inter (by rw [hR]; exact ordConnected_Ioc)
  have hopen : IsOpen (Subtype.val ⁻¹' ((Ioc (-S) 0 ∩ Ioo a 0) ∩ R.times) :
      Set R.times) := by
    have he : (Subtype.val ⁻¹' ((Ioc (-S) 0 ∩ Ioo a 0) ∩ R.times) : Set R.times) =
        {t : R.times | a < (t : ℝ)} ∩ {t : R.times | (t : ℝ) < 0} := by
      ext t
      exact ⟨fun h => ⟨h.1.2.1, h.1.2.2⟩, fun h => ⟨⟨R.subset t.2, h.1, h.2⟩, t.2⟩⟩
    rw [he]
    exact (isOpen_lt continuous_const continuous_subtype_val).inter
      (isOpen_lt continuous_subtype_val continuous_const)
  have hleft : ∀ t : ((Ioc (-S) 0 ∩ Ioo a 0) ∩ R.times : Set ℝ),
      IsLeftAccumulationTime ((Ioc (-S) 0 ∩ Ioo a 0) ∩ R.times) t := by
    intro t
    have h1 : a < (t : ℝ) := t.2.1.2.1
    have h2 : (t : ℝ) < 0 := t.2.1.2.2
    refine isLeftAccumulationTime_of_ordConnected hJ t
      ⟨⟨(a + t) / 2, ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩⟩, ?_⟩
    · linarith
    · linarith
    · linarith
    · linarith
    · exact hmem _ (by linarith) (by linarith)
    · exact show (a + t) / 2 < (t : ℝ) by linarith
  exact (isRegularPoint_restrict_iff (F := R.flow) inter_subset_right hJ hopen hleft
    (limitRowWindowPointOn Z φ R M a hs hsw y)).mp hy

/-- **(W4) `LimitRowSlabLimitOnRadiusSingularStatement E`: Lemma 15.16(b) on a window of a
limit over `(-S, 0]`** (Claim 15.17(a), l.4782; window sibling of
`thm1528RadiusSingular_of_chartRealization`). Take row points `xᵢ → z` within the window
correspondence (`exists_pointConvergesWithin_of_full_times`). If `r̃(z) > 0`, the radii
`r_Rm(xᵢ)` have positive `liminf`; the window chart realization
(`limitRowWindowChartRealizationOn`) gives the bounds of Definition 9.20, so the window point of
`z` lies in `ℛ*` (`isSmoothAt_of_eventually_chart_bounds`), hence is regular in the window
(`lemma923_chart_uniform_bounded`), hence `z ∈ ℛ`
(`limitRowWindowPointOn_mem_regularPart_of_window`), a contradiction. -/
theorem limitRowSlabLimitOnRadiusSingular : LimitRowSlabLimitOnRadiusSingularStatement E := by
  intro _ Y Z S hS φ R C hZ a M hSa hSet rad hrad z hz hzt
  by_contra h0
  have ha : a < 0 := hzt.1.trans hzt.2
  have hlt : ∀ k, (Z (φ (k + M))).shiftStart < a := fun k => by
    have h := hS (φ (k + M))
    rw [LimitRow.shiftStart_eq_neg_inv]
    linarith
  have hInw := limitRowWindowOn_nontrivial hSa ha hlt hSet
  obtain ⟨W, hW, hconv, -⟩ := hSet.converges.exists_pointConvergesWithin_of_full_times
    (hSet.ordConnected none) (fun k => hSet.fullyDefined (some k))
    (fun k => (hInw (some k)).nonempty) hSet.hConcentrated
    (limitRowWindowPointOn Z φ R M a z.time.2 hzt z.point)
  have hpos : 0 < liminf (fun k => curvatureRadius (Z (φ (k + M))).S
      (limitRowWindowRowPointOn Z φ R M a k (W (some k)))
      ((Z (φ (k + M))).T + (W (some k)).time)) atTop := by
    rw [(hrad z hzt W hW hconv).liminf_eq]
    exact pos_iff_ne_zero.2 h0
  obtain ⟨r, α, hr, hα, hc⟩ :=
    limitRowWindowChartRealizationOn Z S hS φ R C hZ a M hSa hSet W hconv hpos
  have hsm := isSmoothAt_of_eventually_chart_bounds (hI := hSet.ordConnected_times)
    (hIn := hInw) (hcompat := hSet.regularPartsCompatible') W hconv
    (limitRowWindowOn_htop (W none)) hr hα hc
  have hreg := (lemma923_chart_uniform_bounded hSet hSet.ordConnected_times hInw
    hSet.regularPartsCompatible' (W none) hsm (limitRowWindowOn_htop (W none))).1
  rw [hW] at hreg
  exact hz (limitRowWindowPointOn_mem_regularPart_of_window Z φ R hZ.2.1 M hSa.le z.time.2
    hzt z.point hreg)

/-- **(W) over (W2) and (W3)**, (W1) and (W4) being proved (`limitRowSlabLimitOnSetting`,
`limitRowSlabLimitOnRadiusSingular`). -/
theorem limitRowSlabLimitOnStarCover_of_selection_cover
    (hsel : ∀ n : ℕ, LimitRowSlabLimitOnRadiusSelectionStatement (EuclideanSpace ℝ (Fin n)))
    (hcov : ∀ n : ℕ, LimitRowSlabLimitOnCoverStatement (EuclideanSpace ℝ (Fin n)) n) :
    LimitRowSlabLimitOnStarCoverStatement :=
  limitRowSlabLimitOnStarCover_of_selection_cover_singular hsel hcov
    (fun _ => limitRowSlabLimitOnRadiusSingular)

end RicciFlow.Bamler.Structure
