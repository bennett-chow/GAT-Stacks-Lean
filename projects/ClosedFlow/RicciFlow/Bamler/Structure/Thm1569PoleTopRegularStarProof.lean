/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1569PoleTopNullProof
import RicciFlow.Bamler.Structure.Thm1569PoleTopSettingSplit
import RicciFlow.Bamler.Structure.Thm1569PoleTopRestrictNashProof
import RicciFlow.Bamler.Structure.CanonicalSplittingRegularityGeneric
import RicciFlow.Bamler.MetricFlow.SmoothSetTimeRestriction
import RicciFlow.Bamler.MetricFlow.PointApproximationFullTimes

/-! # `ℛ ⊆ ℛ*` below the top of the closed-top window, over two children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Corollary `Cor_RRstar_RR` (l.5264) from
`Thm_NN_in_limit` (b) (l.5253), at `Δ = 1`, within an arbitrary closed-top correspondence `C'`
with `Setting` at `J = {0}` (`Thm1569PoleTopRegularStarStatement`,
`Thm1569PoleTopNullProof.lean`).

## Route

This is the proof of `limitRowRegularStar_of_radiusTransfer` (`LimitRowRegularStar.lean`) with
the window correspondence replaced by `C'`: a regular point `y` at a time `< 0` is the limit of a
family `W` converging within `C'` (`exists_pointConvergesWithin_of_full_times`); the row curvature
radii along `W` have positive `liminf` (child 1); this gives regular charts of the rows with the
bounds of Definition 9.20 at one scale (child 2); and `isSmoothAt_of_eventually_chart_bounds`
puts `y` in `ℛ*(C')`, with `0` a later window time.

The proved window inputs do not transfer: `limitRowWindowRadiusTransfer` goes through
`limitRowRegularStar`, whose proof (`limitRowRegularStar_of_lowerBound_cover`) uses that the
correspondence is the slab-limit correspondence (radius selection along subsequences), and
`limitRowWindowChartRealization_of_children` uses the P-star bound
`limitRowWindowParabolicNeighborhood`, proved for the window correspondence.

## Children

* `Thm1569PoleTopRadiusTransferStatement` (`Thm_NN_in_limit` (b) within `C'`).
  `thm1569PoleTopRadiusTransfer_of_nashTransferCore'` proves it from the generic primed Nash
  core `NashTransferCoreStatement'` and `ε`-regularity, as
  `limitRowWindowRadiusTransfer_of_nashTransfer`.
* `Thm1569PoleTopChartRealizationStatement` (`Lem_tdrrm`, l.5304, within `C'`).

## Glue

`thm1569PoleNashConvergence_of_singularNull`: the pole Nash convergence
`Thm1569PoleNashConvergenceStatement` over the two children and
`Thm1569PoleTopSingularNullStatement`, with the proved setting (`thm1569PoleTopSetting`) and
restriction (`thm1569PoleTopRestrictNash`) children.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Bamler.Entropy
open scoped Topology ENNReal NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

variable (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Child 1 (radius transfer within `C'`; Bamler III `Thm_NN_in_limit` (b), l.5253).** In a
closed-top window setting as in `Thm1569PoleTopRegularStarStatement`, if `W none` is regular at
a time `< 0` and `W` converges within `C'` (time-wise set `{0}`), the curvature radii of the
original rows at the row points of `W (some k)` (untranslated time `T + t`) have positive
`liminf`.

*Why true.* `Thm_NN_in_limit` (a), (c) hold within any correspondence satisfying `Setting`
(`NashTransferCoreStatement'` is stated for every such family); with Bamler I Theorem 10.2 this
gives the radius bound (`thm1569PoleTopRadiusTransfer_of_nashTransferCore'`). -/
def Thm1569PoleTopRadiusTransferStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)],
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → Thm1569WindowSetting Z φ R C →
      ∀ (a : ℝ), a < 0 → ∀ M : ℕ, (∀ j, (Z (φ (j + M))).shiftStart < a) →
      ∀ (C' : MetricFlow.Correspondence.{u, u}
          (fun o => (limitRowTopWindow Z φ R M a o).flow) (Iic (0 : ℝ) ∩ Ioc a 0)),
        Setting (limitRowTopWindow Z φ R M a) C' {0} (bamlerHn (Module.finrank ℝ E)) →
      ∀ W : ∀ o, (limitRowTopWindow Z φ R M a o).flow.SpaceTime, ((W none).time : ℝ) < 0 →
        W none ∈ (limitRowTopWindow Z φ R M a none).flow.regularPart →
        C'.PointConvergesWithin (fun o => (W o).time) (fun o => (W o).point) {0} →
        0 < liminf (fun k => curvatureRadius (Z (φ (k + M))).S (W (some k)).point.val
          ((Z (φ (k + M))).T + (W (some k)).time)) atTop

/-- **Child 2 (chart realization within `C'`; Bamler III l.5304, `Lem_tdrrm`, with
`Lem_conv_P_star`, l.5277).** In a closed-top window setting, row points `W (some k)`
converging within `C'` to a point at a time `< 0`, with curvature radii of positive `liminf`,
carry for large `k` regular charts of the closed-top window rows with the bounds of
Definition 9.20 at one scale.

*Why true.* As `limitRowWindowChartRealization_of_children`: the P-star bound to the pole
(`Lem_conv_P_star`) uses only the convergence of the backward kernels and of the pair conjugate
flows within the correspondence, which holds within `C'` (`Setting`), and the row charts
(`LimitRow.exists_windowRegularChart`) are intrinsic to the rows; the window margin is
`(a, 0)`, available since `t(W none) < 0`. -/
def Thm1569PoleTopChartRealizationStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)],
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → Thm1569WindowSetting Z φ R C →
      ∀ (a : ℝ), a < 0 → ∀ M : ℕ, (∀ j, (Z (φ (j + M))).shiftStart < a) →
      ∀ (C' : MetricFlow.Correspondence.{u, u}
          (fun o => (limitRowTopWindow Z φ R M a o).flow) (Iic (0 : ℝ) ∩ Ioc a 0)),
        Setting (limitRowTopWindow Z φ R M a) C' {0} (bamlerHn (Module.finrank ℝ E)) →
      ∀ W : ∀ o, (limitRowTopWindow Z φ R M a o).flow.SpaceTime, ((W none).time : ℝ) < 0 →
        C'.PointConvergesWithin (fun o => (W o).time) (fun o => (W o).point) {0} →
        0 < liminf (fun k => curvatureRadius (Z (φ (k + M))).S (W (some k)).point.val
          ((Z (φ (k + M))).T + (W (some k)).time)) atTop →
        ∃ r α : ℝ, 0 < r ∧ 0 < α ∧ ∀ᶠ k in atTop,
          ∃ (ψ : (limitRowTopWindow Z φ R M a (some k)).flow.RegularChart) (y : ψ.Carrier)
            (ht : ((W (some k)).time : ℝ) ∈ ψ.times),
            ψ.toSpaceTime (y, ⟨_, ht⟩) = W (some k) ∧
            (ψ.toChartFlow y (W (some k)).time).Bounds r α ∧
            Icc (((W (some k)).time : ℝ) - r ^ 2) ((W (some k)).time + r ^ 2) ⊆ ψ.openTimes

/-- **`Cor_RRstar_RR` within `C'`, over the radius-transfer and chart-realization children.**
The proof of `limitRowRegularStar_of_radiusTransfer`, with `0` as the later window time. -/
theorem thm1569PoleTopRegularStar_of_children
    (htr : Thm1569PoleTopRadiusTransferStatement.{u} E)
    (hreal : Thm1569PoleTopChartRealizationStatement.{u} E) :
    Thm1569PoleTopRegularStarStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ hW a ha M hM C' hS hIn y hy hreg
  obtain ⟨W, hW0, hconv, -⟩ := hS.converges.exists_pointConvergesWithin_of_full_times
    (hS.ordConnected none) (fun k => hS.fullyDefined (some k))
    (fun k => (hIn (some k)).nonempty) hS.hConcentrated y
  subst hW0
  obtain ⟨r, α, hr, hα, hc⟩ := hreal Y Z hlim φ R C hZ hW a ha M hM C' hS W hy hconv
    (htr Y Z hlim φ R C hZ hW a ha M hM C' hS W hy hreg hconv)
  exact isSmoothAt_of_eventually_chart_bounds W hconv
    ⟨0, ⟨show (0 : ℝ) ≤ 0 from le_rfl, ha, le_rfl⟩, hy⟩ hr hα hc

/-- **Child 1 from the primed Nash core** (Bamler III `Thm_NN_in_limit` (a), (c) within `C'`,
with Bamler I Theorem 10.2). The closed-top window rows are restriction-branch support rows
(`limitRowTopWindowNashSupportRow'`, pole time `0`), so the generic core gives a scale `r` with
`𝒩_{x_k}(r²) ≥ -ε` in the translated rows, hence in the original rows
(`LimitRow.pointedNashEntropy_shift`), and `ε`-regularity gives `r_Rm ≥ ε r`. -/
theorem thm1569PoleTopRadiusTransfer_of_nashTransferCore'
    (hcore : ∀ [NeZero (Module.finrank ℝ E)], NashTransferCoreStatement'.{u} E) :
    Thm1569PoleTopRadiusTransferStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ _hW a ha M _hM C' hS W hneg hreg hconv
  obtain ⟨ε, hε, -, hrad⟩ := exists_entropy_regularity_scale_model.{u} (E := E)
  obtain ⟨r, hr, hev⟩ := hcore (limitRowTopWindow Z φ R M a) C' {0} hS 1 Y one_pos
    (limitRowTopWindowNashSupportRow' Z φ R M a) ⟨0, fun _ => le_rfl⟩ W hreg
    ⟨0, ⟨show (0 : ℝ) ≤ 0 from le_rfl, ha, le_rfl⟩, hneg⟩ hconv ε hε
  have hstart : Tendsto (fun k => (Z (φ (k + M))).shiftStart) atTop atBot :=
    (LimitRow.shiftStart_tendsto_atBot Z hlim).comp
      (hZ.1.tendsto_atTop.comp (tendsto_add_atTop_nat M))
  have hrad' : ∀ᶠ k in atTop, ENNReal.ofReal (ε * r) ≤ curvatureRadius (Z (φ (k + M))).S
      (W (some k)).point.val ((Z (φ (k + M))).T + (W (some k)).time) := by
    filter_upwards [hev, hstart.eventually_le_atBot (a - r ^ 2)] with k hk hk2
    obtain ⟨-, hN⟩ := hk
    have hmem : ((W (some k)).time : ℝ) ∈ Icc (Z (φ (k + M))).shiftStart 0 ∩ Ioc a 0 :=
      (W (some k)).time.2.1
    have hlt : ((W (some k)).time : ℝ) - r ^ 2 < (W (some k)).time :=
      sub_lt_self _ (pow_pos hr 2)
    have hN' : -ε ≤ pointedNashEntropy (Z (φ (k + M))).shiftMetric (Z (φ (k + M))).shiftKernel
        (((W (some k)).time : ℝ) - r ^ 2) ((W (some k)).time : ℝ) (W (some k)).point.val := hN
    have hshift := (Z (φ (k + M))).pointedNashEntropy_shift hlt
      ((Z (φ (k + M))).Icc_add_subset (by linarith [hmem.2.1]) hmem.1.2)
      (W (some k)).point.val
    have hT := (Z (φ (k + M))).shiftStart_eq
    refine hrad (Z (φ (k + M))).M (Z (φ (k + M))).D (Z (φ (k + M))).S
      (Z (φ (k + M))).interval (Z (φ (k + M))).regular (Z (φ (k + M))).flow
      (Z (φ (k + M))).K (Z (φ (k + M))).kernel _ _ r hr ?_ ?_
    · intro s hs
      apply (Z (φ (k + M))).window
      constructor
      · linarith [hs.1, hmem.2.1]
      · linarith [hs.2, hmem.1.2]
    · convert hN'.trans_eq hshift using 2
      ring_nf
  have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (ε * r) := ENNReal.ofReal_pos.mpr (mul_pos hε hr)
  exact hpos.trans_le (le_liminf_of_le (by isBoundedDefault) hrad')

/-- **The pole Nash convergence of Theorem 15.69 over the singular-slice nullity** and the two
children of `ℛ ⊆ ℛ*(C')`: `thm1569PoleNashConvergence_of_children` with the proved setting
(`thm1569PoleTopSetting`) and restriction (`thm1569PoleTopRestrictNash`) children, and the null
condition from `thm1569PoleTopNull_of_children`. -/
theorem thm1569PoleNashConvergence_of_singularNull
    (htr : Thm1569PoleTopRadiusTransferStatement.{u} E)
    (hreal : Thm1569PoleTopChartRealizationStatement.{u} E)
    (hsing : Thm1569PoleTopSingularNullStatement.{u} E) :
    Thm1569PoleNashConvergenceStatement.{u} E :=
  thm1569PoleNashConvergence_of_children thm1569PoleTopSetting
    (thm1569PoleTopNull_of_children E (thm1569PoleTopRegularStar_of_children E htr hreal) hsing)
    thm1569PoleTopRestrictNash

end RicciFlow.Bamler.Structure
