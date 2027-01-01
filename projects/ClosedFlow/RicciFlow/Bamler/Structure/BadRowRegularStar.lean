/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RegularPartSmoothSetAe
import RicciFlow.Bamler.MetricFlow.SmoothSetTimeRestriction
import RicciFlow.Bamler.MetricFlow.PointApproximationFullTimes
import RicciFlow.Bamler.Regularity.CurvatureRadius

/-! # `R ⊆ R*` on bad-row slab windows, closed over the chart-bound transfer

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Corollary `Cor_RRstar_RR` (l.5264),
proved from Theorem `Thm_NN_in_limit` (b), (c). The window `Ioo a 0` has no greatest time,
so the terminal clauses of Definition 9.20 are vacuous and smoothness at a point of the
window limit follows from points of the rows converging to it within the window
correspondence, at which the rows carry regular charts with the bounds of Definition 9.20
at one fixed scale (`isSmoothAt_of_eventually_chart_bounds`).

* `BadRowWindowChartBoundsStatement E n` (**child**): at every regular point of the window
  limit there is such a converging sequence with uniform chart bounds.
* `badRowRegularStar_of_chartBounds`: `BadRowRegularStarStatement E n` over the child.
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

variable (E) in
/-- **Child (chart bounds at regular points; `Thm_NN_in_limit` (b), (c)).** At every
regular point of the window limit there are row points converging to it within the window
correspondence carrying regular charts with the bounds of Definition 9.20 at one scale.
It follows from the two finer children below (`badRowRegularStar_of_radiusTransfer`). -/
def BadRowWindowChartBoundsStatement (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  ∀ (Y : ℝ) (X : ℕ → CodimTwoBadRowGen.{u} E n Y),
    Tendsto (fun i => (X i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (badRowFamily X φ R o).flow)
        (Iic (0 : ℝ))),
      IsBadRowSlabLimit X φ R C → ∀ (a : ℝ) (M : ℕ),
      Setting (badRowWindow X φ R M a) (badRowWindowCorrespondence X φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ xInf ∈ (badRowWindow X φ R M a none).flow.regularPart,
      ∃ Z : ∀ o, (badRowWindow X φ R M a o).flow.SpaceTime, Z none = xInf ∧
        (badRowWindowCorrespondence X φ R C M a).PointConvergesWithin
          (fun o => (Z o).time) (fun o => (Z o).point) (∅ ∩ Ioo a 0) ∧
        ∃ r α : ℝ, 0 < r ∧ 0 < α ∧ ∀ᶠ k in atTop,
          ∃ (ψ : (badRowWindow X φ R M a (some k)).flow.RegularChart) (y : ψ.Carrier)
            (ht : ((Z (some k)).time : ℝ) ∈ ψ.times),
            ψ.toSpaceTime (y, ⟨_, ht⟩) = Z (some k) ∧
            (ψ.toChartFlow y (Z (some k)).time).Bounds r α ∧
            Icc (((Z (some k)).time : ℝ) - r ^ 2) ((Z (some k)).time + r ^ 2) ⊆ ψ.openTimes

/-- The point of the underlying row manifold under a point of the `k`-th window row. -/
def badRowWindowRowPoint [NeZero (Module.finrank ℝ E)] {n : ℕ} {Y : ℝ}
    (X : ℕ → CodimTwoBadRowGen.{u} E n Y) (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (M : ℕ) (a : ℝ) (k : ℕ) (z : (badRowWindow X φ R M a (some k)).flow.SpaceTime) :
    (X (φ (k + M))).M :=
  z.point.val

variable (E) in
/-- **Child (radius transfer; Bamler III `Thm_NN_in_limit` (a), (b), (c), l.5245).** If
`x_∞` is regular and `x_i → x_∞` within the window correspondence, then the curvature radii
of the rows at `x_i` (untranslated time `T_i + t_i`) have positive `liminf`. True: by (c),
`𝒩_{x_∞}(r²) ≥ -ε₀/2` for small `r` with `dν_{x_∞; t-r²}(S*) = 0` (a.e. `r`, by
`Thm_SS_dimension_bound_limit`); by (a), `𝒩_{x_i}(r²) ≥ -ε₀` for large `i`; Bamler I,
Theorem 10.2 (`ε`-regularity) gives `r_Rm(x_i) ≥ ε₀ r`. The rows satisfy the
noncollapsing setting of Subsection 15.1 (`-Y ≤ 𝒩_{p,T}(1)`, slabs exhausting `(-∞, 0]`). -/
def BadRowWindowRadiusTransferStatement (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  ∀ (Y : ℝ) (X : ℕ → CodimTwoBadRowGen.{u} E n Y),
    Tendsto (fun i => (X i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (badRowFamily X φ R o).flow)
        (Iic (0 : ℝ))),
      IsBadRowSlabLimit X φ R C → ∀ (a : ℝ) (M : ℕ),
      Setting (badRowWindow X φ R M a) (badRowWindowCorrespondence X φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ Z : ∀ o, (badRowWindow X φ R M a o).flow.SpaceTime,
        Z none ∈ (badRowWindow X φ R M a none).flow.regularPart →
        (badRowWindowCorrespondence X φ R C M a).PointConvergesWithin
          (fun o => (Z o).time) (fun o => (Z o).point) (∅ ∩ Ioo a 0) →
        0 < liminf (fun k => curvatureRadius (X (φ (k + M))).S
          (badRowWindowRowPoint X φ R M a k (Z (some k)))
          ((X (φ (k + M))).T + (Z (some k)).time)) atTop

variable (E) in
/-- **Child (chart realization of Definition 9.20 from a radius bound).** Row points
converging within the window correspondence with curvature radii of positive `liminf` carry,
for large `i`, regular charts of the window rows with the bounds of Definition 9.20 at one
scale. Bamler III l.5304 (`Lem_tdrrm` with Bamler II, existence of converging sequences).
True: shrink `r` below the radius `liminf` and the window margins; the charts are the
support charts of the rows (`ricciFlowHeatKernelSupportRegularChart`, restricted to the
window), the curvature clause is the radius bound, and the volume clause is the
noncollapsing bound from the entropy at `x_i` (Bamler III l.5277: `Lem_conv_P_star` and
`Prop_NN_variation_bound`). The `ℝⁿ`, left-open analogue is
`isSmoothAt_of_original_parabolicNeighborhood_curvatureRadius_liminf_pos`. -/
def BadRowWindowChartRealizationStatement (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  ∀ (Y : ℝ) (X : ℕ → CodimTwoBadRowGen.{u} E n Y),
    Tendsto (fun i => (X i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (badRowFamily X φ R o).flow)
        (Iic (0 : ℝ))),
      IsBadRowSlabLimit X φ R C → ∀ (a : ℝ) (M : ℕ),
      Setting (badRowWindow X φ R M a) (badRowWindowCorrespondence X φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ Z : ∀ o, (badRowWindow X φ R M a o).flow.SpaceTime,
        (badRowWindowCorrespondence X φ R C M a).PointConvergesWithin
          (fun o => (Z o).time) (fun o => (Z o).point) (∅ ∩ Ioo a 0) →
        0 < liminf (fun k => curvatureRadius (X (φ (k + M))).S
          (badRowWindowRowPoint X φ R M a k (Z (some k)))
          ((X (φ (k + M))).T + (Z (some k)).time)) atTop →
        ∃ r α : ℝ, 0 < r ∧ 0 < α ∧ ∀ᶠ k in atTop,
          ∃ (ψ : (badRowWindow X φ R M a (some k)).flow.RegularChart) (y : ψ.Carrier)
            (ht : ((Z (some k)).time : ℝ) ∈ ψ.times),
            ψ.toSpaceTime (y, ⟨_, ht⟩) = Z (some k) ∧
            (ψ.toChartFlow y (Z (some k)).time).Bounds r α ∧
            Icc (((Z (some k)).time : ℝ) - r ^ 2) ((Z (some k)).time + r ^ 2) ⊆ ψ.openTimes

/-- **`Cor_RRstar_RR`, `R ⊆ R*`, closed over the chart-bound child.** -/
theorem badRowRegularStar_of_chartBounds {n : ℕ}
    (hchart : BadRowWindowChartBoundsStatement.{u} E n) :
    BadRowRegularStarStatement.{u} E n := by
  intro _ hn Y X hlim φ R C hX a M hS hI hIn hcompat xInf hx
  obtain ⟨Z, hZ, hconv, r, α, hr, hα, hc⟩ := hchart hn Y X hlim φ R C hX a M hS xInf hx
  subst hZ
  exact isSmoothAt_of_eventually_chart_bounds Z hconv (badRowTail_restrict_htop (Z none))
    hr hα hc

/-- **`Cor_RRstar_RR`, `R ⊆ R*`, closed over the radius-transfer and chart-realization
children.** The converging sequence is `exists_pointConvergesWithin_of_full_times`
(Bamler II, existence of converging sequences). -/
theorem badRowRegularStar_of_radiusTransfer {n : ℕ}
    (htr : BadRowWindowRadiusTransferStatement.{u} E n)
    (hreal : BadRowWindowChartRealizationStatement.{u} E n) :
    BadRowRegularStarStatement.{u} E n := by
  intro _ hn Y X hlim φ R C hX a M hS hI hIn hcompat xInf hx
  obtain ⟨Z, hZ, hconv, -⟩ := hS.converges.exists_pointConvergesWithin_of_full_times
    (hS.ordConnected none) (fun k => hS.fullyDefined (some k))
    (fun k => (hIn (some k)).nonempty) hS.hConcentrated xInf
  subst hZ
  obtain ⟨r, α, hr, hα, hc⟩ := hreal hn Y X hlim φ R C hX a M hS Z hconv
    (htr hn Y X hlim φ R C hX a M hS Z hx hconv)
  exact isSmoothAt_of_eventually_chart_bounds Z hconv (badRowTail_restrict_htop (Z none))
    hr hα hc

end RicciFlow.Bamler.Structure
