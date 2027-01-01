/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1560LocalSurvivalDelta
import RicciFlow.Bamler.Structure.Thm1528NullEveryOfCover
import RicciFlow.Bamler.Structure.Thm1528SublevelCoverProof
import RicciFlow.Bamler.Structure.LimitRowWindowRowChart

/-! # The window null condition of Theorem 15.60 at `Δ ≥ 3`, from Theorem 15.28(b)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.28(b)
(`Thm_SS_dimension_bound_limit`, l.4996), Lemma 15.16(a),(b) (`Lem_tdrrm`, l.4741–4760),
Claim 15.17(a) (`Cl_rrm_conv_pt`, l.4782), `Cor_RRstar_RR` (l.5264), and the window null
condition `eq_dnu_SS_0_condition` used in the proof of Theorem 15.60 (l.5453).

## The subsequence obstruction, and why it does not bite

`Thm1528NullSliceEveryStatement` gives `𝒮*_t = {r̃ = 0}_t` measure zero only for a radius
`r̃` of the sequence itself (`IsThm1528Radius`), which exists only along a subsequence
`φ ∘ ψ` (`Thm1528RadiusSelectionStatement`). The window null condition concerns the complement
of `ℛ*(φ)`, and `ℛ*(φ) ⊆ ℛ*(φ ∘ ψ)` runs the wrong way. The way round is the singular set
`𝒮 = R.flow.singularPart` of the limit, which does not depend on the subsequence:

* `ℛ*(φ)ᶜ ⊆ 𝒮` at window times, by `ℛ ⊆ ℛ*(φ)` (`Cor_RRstar_RR`,
  `LimitRowRegularStarStatement`, which holds for every sequence);
* `𝒮 ⊆ {r̃(φ ∘ ψ) = 0}` at window times of `φ ∘ ψ` (Lemma 15.16(b), proved here as
  `thm1528RadiusSingular_of_chartRealization` from the proved chart realization: a positive
  radius limit gives a point of `ℛ*`, and `ℛ* ⊆ ℛ`);
* `{r̃(φ ∘ ψ) = 0}_t` has measure zero (Theorem 15.28(b) along `φ ∘ ψ`, Lane C's
  `thm1528NullEveryOfCover`).

So `𝒮_t` has measure zero for every `t < 0` (`thm1528SingularSlice_isMeasureZero`), and the
original `Thm1560WindowNullStatement` holds for the given `φ`
(`thm1560WindowNull_of_thm1528`). The window kernel is the kernel of `R.flow` (the restriction
is definitional), so Definition 3.19 gives the window measure directly.

## Results

* `thm1528RadiusSingular_of_chartRealization` — `Thm1528RadiusSingularStatement`, proved over
  the proved `LimitRowWindowChartRealizationStatement`.
* `thm1528SingularSlice_isMeasureZero` — `𝒮_t` has measure zero, `t < 0`, `Δ ≥ 3`, over the
  cover (15.28(a)) and the radius selection (15.16(a)).
* `thm1560WindowNull_of_thm1528` — `Thm1560WindowNullStatement`, over the cover, the selection
  and `ℛ ⊆ ℛ*`.
* `Thm1560WindowNullAtStatement` — the window null condition at subsequence data
  `(φ', C')` of the shape returned by `Thm1560WindowRadiusStatement`; it is implied by
  `Thm1560WindowNullStatement` (`thm1560WindowNullAt_of_windowNull`) and is not needed.
* `thm1560LocalSurvival_of_leaves_delta'`, `thm1560LocalSurvival_of_leaves_delta''` — local
  survival over `Thm1560WindowRadiusStatement` and the Theorem 15.28 inputs.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff ENNReal Topology NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Chart realization on limit-row windows, closed** (`LimitRowWindowChartRealizationStatement`
from the proved row chart and P-star steps). -/
theorem limitRowWindowChartRealization : LimitRowWindowChartRealizationStatement.{u} E :=
  limitRowWindowChartRealization_of_children limitRowWindowRowChart
    limitRowWindowParabolicNeighborhood

/-- **Lemma 15.16(b): `r̃ = 0` on `𝒮` at window times** (`Thm1528RadiusSingularStatement`;
Claim 15.17(a), l.4782). Take row points `xᵢ → z` within the window correspondence
(`exists_pointConvergesWithin_of_full_times`). If `r̃(z) > 0`, the radii `r_Rm(xᵢ)` have
positive `liminf`; the chart realization gives the bounds of Definition 9.20, so the window
point of `z` lies in `ℛ*` (`isSmoothAt_of_eventually_chart_bounds`), hence `z ∈ ℛ`
(`limitRowStar_subset_regularPart`), a contradiction. -/
theorem thm1528RadiusSingular_of_chartRealization
    (hreal : LimitRowWindowChartRealizationStatement.{u} E) :
    Thm1528RadiusSingularStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ a M hlt hS rad hrad z hz hzt
  by_contra h0
  have ha : a < 0 := hzt.1.trans hzt.2
  have hInw := limitRowWindow_nontrivial ha hlt hS
  obtain ⟨W, hW, hconv, -⟩ := hS.converges.exists_pointConvergesWithin_of_full_times
    (hS.ordConnected none) (fun k => hS.fullyDefined (some k))
    (fun k => (hInw (some k)).nonempty) hS.hConcentrated
    (limitRowWindowPoint Z φ R M a z.time.2 hzt z.point)
  have hpos : 0 < liminf (fun k => curvatureRadius (Z (φ (k + M))).S
      (limitRowWindowRowPoint Z φ R M a k (W (some k)))
      ((Z (φ (k + M))).T + (W (some k)).time)) atTop := by
    rw [(hrad z hzt W hW hconv).liminf_eq]
    exact pos_iff_ne_zero.2 h0
  obtain ⟨r, α, hr, hα, hc⟩ := hreal Y Z hlim φ R C hZ a M hS W hconv hpos
  have hsm : W none ∈ smoothSet (limitRowWindowCorrespondence Z φ R C M a) (∅ ∩ Ioo a 0)
      hS.ordConnected_times hInw hS.regularPartsCompatible' :=
    isSmoothAt_of_eventually_chart_bounds W hconv (limitRowWindow_htop (W none)) hr hα hc
  rw [hW] at hsm
  exact hz (limitRowStar_subset_regularPart hZ.2.1 hS hS.ordConnected_times hInw
    hS.regularPartsCompatible' ⟨hzt, hsm⟩)

/-- **`𝒮_t` has measure zero for every `t < 0`, at `Δ ≥ 3`** (Theorem 15.28(b) with
Lemma 15.16(b)). Pass to the subsequence `φ ∘ ψ` carrying a radius `r̃`
(`Thm1528RadiusSelectionStatement`); in the window `(t - 1, 0)` of a far tail of `φ ∘ ψ`,
`{r̃ = 0}_t` has measure zero (`thm1528NullEveryOfCover`) and contains `𝒮_t`
(`thm1528RadiusSingular_of_chartRealization`). The flow `R.flow` is the same for `φ` and
`φ ∘ ψ`. -/
theorem thm1528SingularSlice_isMeasureZero {n Δ : ℕ} [NeZero (Module.finrank ℝ E)]
    (hcov : Thm1528CoverStatement.{u} E n Δ) (hsel : Thm1528RadiusSelectionStatement.{u} E)
    (hn : Module.finrank ℝ E = n) (hΔ : CanonicalSplittingRegularity.{u} n Δ) (h3 : 3 ≤ Δ)
    {Y : ℝ} {Z : ℕ → LimitRow.{u} E Y} (hlim : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0))
    {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))}
    (hZ : IsLimitRowSlabLimit Z φ R C) (t : R.times) (ht : (t : ℝ) < 0) :
    R.flow.IsMeasureZeroSubset t {x | (⟨t, x⟩ : R.flow.SpaceTime) ∈ R.flow.singularPart} := by
  obtain ⟨ψ, hψ, rad, hrad⟩ := hsel Y Z hlim φ R C hZ
  have hZ' := isLimitRowSlabLimit_subseq hZ hψ
  obtain ⟨N, hN⟩ := hZ'.exists_setting_restrict hlim ((t : ℝ) - 1)
  obtain ⟨hlt, hS⟩ := hN N le_rfl
  have hradN := hrad _ N hlt hS
  have htw : (t : ℝ) ∈ Ioo ((t : ℝ) - 1) 0 := ⟨by linarith, ht⟩
  have h0 := thm1528NullEveryOfCover hcov hn hΔ h3 Y Z hlim (φ ∘ ψ) R _ hZ' _ N hlt hS rad
    hradN t htw
  refine h0.mono ?_
  intro x hx
  exact ⟨htw, thm1528RadiusSingular_of_chartRealization limitRowWindowChartRealization Y Z hlim
    (φ ∘ ψ) R _ hZ' _ N hlt hS rad hradN _ hx htw⟩

/-- **The window null condition of Theorem 15.60 at `Δ ≥ 3`** (`Thm1560WindowNullStatement`,
for the given sequence `φ`), over Theorem 15.28(a) (`Thm1528CoverStatement`), the radius
selection of Lemma 15.16(a) (`Thm1528RadiusSelectionStatement`) and `ℛ ⊆ ℛ*`
(`LimitRowRegularStarStatement`). A window point outside `ℛ*` is not regular in the window
(`ℛ ⊆ ℛ*`), hence not regular in `R` (`limitRowWindowPoint_mem_regularPart`); so the set lies in
`𝒮` at a time `s < 0`, which has measure zero (`thm1528SingularSlice_isMeasureZero`), and the
window kernel is the kernel of `R.flow` from the later point `x`. -/
theorem thm1560WindowNull_of_thm1528 {n Δ : ℕ} (hcov : Thm1528CoverStatement.{u} E n Δ)
    (hsel : Thm1528RadiusSelectionStatement.{u} E)
    (hstar : LimitRowRegularStarStatement.{u} E) :
    Thm1560WindowNullStatement.{u} E n Δ := by
  intro _ hn hΔ h3 Y Z hlim φ R C hZ a M hlt hS hIn x r hr hbase
  have hr2 : 0 < r ^ 2 := pow_pos hr 2
  have hx0 : (x.time : ℝ) < 0 := x.time.2.1.2.2
  have hts : (⟨(x.time : ℝ) - r ^ 2, hbase.2⟩ : R.times) < ⟨x.time, x.time.2.2⟩ := by
    change (x.time : ℝ) - r ^ 2 < x.time
    linarith
  have h0 := thm1528SingularSlice_isMeasureZero hcov hsel hn hΔ h3 hlim hZ
    ⟨(x.time : ℝ) - r ^ 2, hbase.2⟩ (by change (x.time : ℝ) - r ^ 2 < 0; linarith)
    ⟨x.time, x.time.2.2⟩ hts x.point
  refine measure_mono_null ?_ h0
  intro y hy hreg
  exact hy (hstar Y Z hlim φ R C hZ a M hS hS.ordConnected_times hIn
    hS.regularPartsCompatible' (limitRowWindowPoint_mem_regularPart Z φ R hZ.2.1 M a hbase.2
      hbase.1.2 y hreg))

variable (E) in
/-- **The window null condition at the subsequence data of `Thm1560WindowRadiusStatement`.**
For a limit-row slab limit `(φ, R, C)` and data `(φ', C', rad)` of the shape returned by
`Thm1560WindowRadiusStatement` (a slab limit `(φ', R, C')` of the same `R` with a window radius
`rad`), the null condition `eq_dnu_SS_0_condition` holds on every window of `(φ', C')`.

*Why true.* It is the instance `(φ', R, C')` of `Thm1560WindowNullStatement`
(`thm1560WindowNullAt_of_windowNull`), which is proved for every sequence
(`thm1560WindowNull_of_thm1528`); the extra data `φ, C, rad` are not used. -/
def Thm1560WindowNullAtStatement (n Δ : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  CanonicalSplittingRegularity.{u} n Δ → 3 ≤ Δ →
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C →
    ∀ (φ' : ℕ → ℕ) (C' : MetricFlow.Correspondence.{u, u}
        (fun o => (limitRowFamily Z φ' R o).flow) (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ' R C' → ∀ rad : R.flow.SpaceTime → ℝ≥0∞,
      (∀ (a : ℝ) (M : ℕ), (∀ j, (Z (φ' (j + M))).shiftStart < a) →
        Setting (limitRowWindow Z φ' R M a) (limitRowWindowCorrespondence Z φ' R C' M a)
          (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
        ∀ X : ∀ o, (limitRowWindow Z φ' R M a o).flow.SpaceTime,
          (limitRowWindowCorrespondence Z φ' R C' M a).PointConvergesWithin
            (fun o => (X o).time) (fun o => (X o).point) (∅ ∩ Ioo a 0) →
          Tendsto (fun k => (limitRowWindowNashSupportRow' Z φ' R M a k).radius (X (some k)))
            atTop (𝓝 (rad (R.flow.restrictSpaceTimeEquiv inter_subset_right (X none)).val))) →
    ∀ (a : ℝ) (M : ℕ), (∀ j, (Z (φ' (j + M))).shiftStart < a) →
      ∀ hS : Setting (limitRowWindow Z φ' R M a) (limitRowWindowCorrespondence Z φ' R C' M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)),
      ∀ hIn : ∀ o, (limitRowWindow Z φ' R M a o).times.Nontrivial,
      ∀ (x : (limitRowWindow Z φ' R M a none).flow.SpaceTime) (r : ℝ), 0 < r →
      ∀ hbase : (x.time : ℝ) - r ^ 2 ∈ (limitRowWindow Z φ' R M a none).times,
        (limitRowWindow Z φ' R M a none).flow.kernel ⟨_, hbase⟩ x.time
            (show (x.time : ℝ) - r ^ 2 ≤ x.time from sub_le_self _ (sq_nonneg r)) x.point
            {y | (⟨⟨_, hbase⟩, y⟩ : (limitRowWindow Z φ' R M a none).flow.SpaceTime) ∉
              smoothSet (limitRowWindowCorrespondence Z φ' R C' M a) (∅ ∩ Ioo a 0)
                hS.ordConnected_times hIn hS.regularPartsCompatible'} = 0

/-- **The subsequence form from the general form**: `Thm1560WindowNullStatement` at
`(φ', R, C')`. -/
theorem thm1560WindowNullAt_of_windowNull {n Δ : ℕ}
    (hnull : Thm1560WindowNullStatement.{u} E n Δ) :
    Thm1560WindowNullAtStatement.{u} E n Δ := by
  intro _ hn hΔ h3 Y Z hlim _ R _ _ φ' C' hZ' _ _ a M hlt hS hIn x r hr hbase
  exact hnull hn hΔ h3 Y Z hlim φ' R C' hZ' a M hlt hS hIn x r hr hbase

/-- **Theorem 15.60, local survival at `Δ ≥ 3`, over Lemma 15.16(a) and the Theorem 15.28
inputs.** `thm1560LocalSurvival_of_leaves_delta` with the window null condition discharged by
`thm1560WindowNull_of_thm1528`. -/
theorem thm1560LocalSurvival_of_leaves_delta' {n Δ : ℕ}
    (hrad : Thm1560WindowRadiusStatement.{u} E) (hcov : Thm1528CoverStatement.{u} E n Δ)
    (hsel : Thm1528RadiusSelectionStatement.{u} E)
    (hstar : LimitRowRegularStarStatement.{u} E) :
    Thm1560LocalSurvivalStatement.{u} E n Δ :=
  thm1560LocalSurvival_of_leaves_delta hrad (thm1560WindowNull_of_thm1528 hcov hsel hstar)

/-- **Theorem 15.60, local survival at `Δ ≥ 3`, over the deepest named children**: the
window radius (Lemma 15.16(a)), Proposition 15.26 as printed
(`Thm1528FullSublevelCoverStatement`), the radius selection and the radius transfer
(`Thm_NN_in_limit`(a),(c)); Theorem 15.28(a) is `thm1528Cover_of_full_selection_transfer` and
`ℛ ⊆ ℛ*` is `limitRowRegularStar_of_radiusTransfer` with the proved chart realization. -/
theorem thm1560LocalSurvival_of_leaves_delta'' {n Δ : ℕ}
    (hrad : Thm1560WindowRadiusStatement.{u} E)
    (hfull : Thm1528FullSublevelCoverStatement.{u} E n Δ)
    (hsel : Thm1528RadiusSelectionStatement.{u} E)
    (htr : LimitRowWindowRadiusTransferStatement.{u} E) :
    Thm1560LocalSurvivalStatement.{u} E n Δ :=
  thm1560LocalSurvival_of_leaves_delta' hrad
    (thm1528Cover_of_full_selection_transfer hfull hsel htr) hsel
    (limitRowRegularStar_of_radiusTransfer htr limitRowWindowChartRealization)

end RicciFlow.Bamler.Structure
