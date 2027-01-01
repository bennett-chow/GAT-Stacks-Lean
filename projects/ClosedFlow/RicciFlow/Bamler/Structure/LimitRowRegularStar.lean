/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RegularPartSliceEngine
import RicciFlow.Bamler.MetricFlow.SmoothSetTimeRestriction
import RicciFlow.Bamler.MetricFlow.PointApproximationFullTimes
import RicciFlow.Bamler.Regularity.CurvatureRadius

/-! # `R ⊆ R*` on limit-row slab windows, closed over the chart-bound transfer

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Corollary `Cor_RRstar_RR` (l.5264),
proved from Theorem `Thm_NN_in_limit` (b), (c), in the general setting `subsec_setup_limit`
of limit rows. This is the limit-row form of `BadRowRegularStar.lean`, with the same proof:
it uses only the slab, entropy and kernel fields of a row, which every `LimitRow` has.

* `LimitRowWindowRadiusTransferStatement E` (**child**): at a regular point of the window
  limit, the curvature radii of the rows at converging points have positive `liminf`.
* `LimitRowWindowChartRealizationStatement E` (**child**): a positive radius `liminf`
  gives regular charts of the window rows with the bounds of Definition 9.20 at one scale.
* `limitRowRegularStar_of_radiusTransfer`: `LimitRowRegularStarStatement E` over the two.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence DifferentialGeometry.PDE.RicciFlow
open scoped Topology ENNReal NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The point of the underlying row manifold under a point of the `k`-th window row. -/
def limitRowWindowRowPoint [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    (Z : ℕ → LimitRow.{u} E Y) (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (M : ℕ) (a : ℝ) (k : ℕ) (z : (limitRowWindow Z φ R M a (some k)).flow.SpaceTime) :
    (Z (φ (k + M))).M :=
  z.point.val

/-- **`htop` on the window**: every limit point of the window lies strictly below a later
window time. -/
theorem limitRowWindow_htop [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {a : ℝ} {M : ℕ} (x : (limitRowWindow Z φ R M a none).flow.SpaceTime) :
    ∃ s ∈ Iic (0 : ℝ) ∩ Ioo a 0, (x.time : ℝ) < s := by
  have h1 : a < (x.time : ℝ) := x.time.2.1.2.1
  have h2 : (x.time : ℝ) < 0 := x.time.2.1.2.2
  exact ⟨(x.time : ℝ) / 2, ⟨show (x.time : ℝ) / 2 ≤ 0 by linarith, by linarith, by linarith⟩,
    by linarith⟩

variable (E) in
/-- **Child (radius transfer; Bamler III `Thm_NN_in_limit` (a), (b), (c), l.5245).** If
`x_∞` is regular and `x_i → x_∞` within the window correspondence, then the curvature radii
of the rows at `x_i` (untranslated time `T_i + t_i`) have positive `liminf`. The limit-row
form of `BadRowWindowRadiusTransferStatement`; it is closed over the Nash-entropy transfer
in `LimitRowRegularStarRadius.lean`. -/
def LimitRowWindowRadiusTransferStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ (a : ℝ) (M : ℕ),
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ W : ∀ o, (limitRowWindow Z φ R M a o).flow.SpaceTime,
        W none ∈ (limitRowWindow Z φ R M a none).flow.regularPart →
        (limitRowWindowCorrespondence Z φ R C M a).PointConvergesWithin
          (fun o => (W o).time) (fun o => (W o).point) (∅ ∩ Ioo a 0) →
        0 < liminf (fun k => curvatureRadius (Z (φ (k + M))).S
          (limitRowWindowRowPoint Z φ R M a k (W (some k)))
          ((Z (φ (k + M))).T + (W (some k)).time)) atTop

variable (E) in
/-- **Child (chart realization of Definition 9.20 from a radius bound).** Row points
converging within the window correspondence with curvature radii of positive `liminf` carry,
for large `i`, regular charts of the window rows with the bounds of Definition 9.20 at one
scale. Bamler III l.5304 (`Lem_tdrrm`). The limit-row form of
`BadRowWindowChartRealizationStatement`; it is closed in `LimitRowRegularStarChart.lean`. -/
def LimitRowWindowChartRealizationStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ (a : ℝ) (M : ℕ),
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ W : ∀ o, (limitRowWindow Z φ R M a o).flow.SpaceTime,
        (limitRowWindowCorrespondence Z φ R C M a).PointConvergesWithin
          (fun o => (W o).time) (fun o => (W o).point) (∅ ∩ Ioo a 0) →
        0 < liminf (fun k => curvatureRadius (Z (φ (k + M))).S
          (limitRowWindowRowPoint Z φ R M a k (W (some k)))
          ((Z (φ (k + M))).T + (W (some k)).time)) atTop →
        ∃ r α : ℝ, 0 < r ∧ 0 < α ∧ ∀ᶠ k in atTop,
          ∃ (ψ : (limitRowWindow Z φ R M a (some k)).flow.RegularChart) (y : ψ.Carrier)
            (ht : ((W (some k)).time : ℝ) ∈ ψ.times),
            ψ.toSpaceTime (y, ⟨_, ht⟩) = W (some k) ∧
            (ψ.toChartFlow y (W (some k)).time).Bounds r α ∧
            Icc (((W (some k)).time : ℝ) - r ^ 2) ((W (some k)).time + r ^ 2) ⊆ ψ.openTimes

/-- **`Cor_RRstar_RR`, `R ⊆ R*` on limit rows, closed over the radius-transfer and
chart-realization children.** The converging sequence is
`exists_pointConvergesWithin_of_full_times` (Bamler II, existence of converging
sequences). -/
theorem limitRowRegularStar_of_radiusTransfer
    (htr : LimitRowWindowRadiusTransferStatement.{u} E)
    (hreal : LimitRowWindowChartRealizationStatement.{u} E) :
    LimitRowRegularStarStatement.{u} E := by
  intro _ Y Z hlim φ R C hX a M hS hI hIn hcompat xInf hx
  obtain ⟨W, hW, hconv, -⟩ := hS.converges.exists_pointConvergesWithin_of_full_times
    (hS.ordConnected none) (fun k => hS.fullyDefined (some k))
    (fun k => (hIn (some k)).nonempty) hS.hConcentrated xInf
  subst hW
  obtain ⟨r, α, hr, hα, hc⟩ := hreal Y Z hlim φ R C hX a M hS W hconv
    (htr Y Z hlim φ R C hX a M hS W hx hconv)
  exact isSmoothAt_of_eventually_chart_bounds W hconv (limitRowWindow_htop (W none))
    hr hα hc

end RicciFlow.Bamler.Structure
