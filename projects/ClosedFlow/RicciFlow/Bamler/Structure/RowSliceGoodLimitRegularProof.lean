/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RowSliceChartCoreProof
import RicciFlow.Bamler.Structure.ConeLimitRowLimitRowAdapterLimit
import RicciFlow.Bamler.Structure.LimitRowAlongCaptureScalarWindow
import RicciFlow.Bamler.Structure.Thm1560WindowNullProof
import RicciFlow.Bamler.Structure.Thm1528WindowFamilyExtensionProof
import RicciFlow.Bamler.Structure.Thm1528SublevelCoverProof
import RicciFlow.Bamler.MetricFlow.SmoothSetTimeRestriction
import RicciFlow.Bamler.MetricFlow.Lemma923ChartExport

/-! # Good limits of row points are regular

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_conv_parab_nbhd` (Theorem 9.58, l.6202),
Definition 9.30 (`ℛ*`) and Lemma 9.23 (`ℛ* ⊆ ℛ` below the top).

`rowSliceGoodLimitRegular` proves the frozen `RowSliceGoodLimitRegularStatement E k Δ` for all
`(k, Δ)`, with no open children. The route:

1. the kernel-slab family of the split static rows is the limit-row family of
   `SplitStaticRows.limitRow` (`rowPointsConvergeWithin_iff_limitRow`, `isLimitRowSlabLimit`);
2. the limit time of the row points is `≤ -1 < 0` (`RowPointsConvergeWithin.tendsto_time`);
3. along a far tail the row points are a window family on `(t(p) - 1, 0)` in a window
   `Setting` (`limitRowAlongWindowFamily`);
4. the radius floor `r_Rm ≥ ρ` of the original rows is a floor for the limit rows (restricting
   the time domain only enlarges the radius), so the chart realization
   (`limitRowWindowChartRealization`: unscathed parabolic neighbourhoods, `|Rm|` bound and the
   volume floor from the entropy floor of the rows) gives the bounds of Definition 9.30 and the
   window limit point lies in `ℛ*` (`isSmoothAt_of_eventually_chart_bounds`);
5. `ℛ* ⊆ ℛ` below the top (`lemma923_chart_uniform_bounded`), and regular points of the window
   limit flow are regular points of `R` (`selbr_window_regular`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence DifferentialGeometry.Analysis.Parabolic
open scoped Manifold ContDiff Topology ENNReal
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The parabolic bound radius can only grow when the time domain shrinks. -/
private theorem parabolicBoundRadius_anti_domain_rsg {X : Type*} {d : ℝ → X → X → ℝ≥0∞}
    {F : ℝ → X → ℝ} {I J : Set ℝ} (hJI : J ⊆ I) (x : X) (t : ℝ) :
    parabolicBoundRadius d F I x t ≤ parabolicBoundRadius d F J x t :=
  iSup₂_le fun r hr => le_iSup₂_of_le
    (f := fun r (_ : IsParabolicBoundRadius d F J x t r) => ENNReal.ofReal r) r
    ⟨hr.1, fun s hs => hr.2 s (hJI hs)⟩ le_rfl

/-- **The curvature radius of a split static row is at most that of its limit row**: the
limit row is the original solution on the smaller time domain `[kernelStart, time]`. -/
theorem SplitStaticRows.curvatureRadius_le_limitRow {k : ℕ} {A : ℝ}
    {X : ℕ → ClosedUnitRicciSource.{u} E} {δ : ℕ → ℝ} {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ}
    (hrows : SplitStaticRows k A X δ y) (i : ℕ) (x : (X i).data.M) (s : ℝ) :
    curvatureRadius (X i).data.S x s ≤ curvatureRadius (hrows.limitRow i).S x s := by
  unfold curvatureRadius
  exact parabolicBoundRadius_anti_domain_rsg
    (fun r hr => (X i).domain.regular_subset ((hrows.hasRegularKernelSlab i).2 hr)) _ _

/-- **Good limits are regular** (Bamler II Theorem 9.58 with `ℛ* ⊆ ℛ`), for all `(k, Δ)`:
the frozen `RowSliceGoodLimitRegularStatement E k Δ`, with no open children. -/
theorem rowSliceGoodLimitRegular {k Δ : ℕ} : RowSliceGoodLimitRegularStatement.{u} E k Δ := by
  intro hdim _hWA A X δ y hrows htime _hself φ hφ R hR hfc hRb hR0 C hCc hCs hconv t hage a
    _ha _hA κ hκ ρ hρ x p hx hp
  let _ : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  have hlim := hrows.limitRow_tolerance_tendsto htime
  have hZ := hrows.isLimitRowSlabLimit htime hφ hR hfc hRb hR0 hCc hCs hconv
  have hpL : LimitRowAlongPointsConverge (hrows.rowSlabCorrespondenceToLimitRow htime C) κ
      (fun i => t (φ (κ i))) x p :=
    (hrows.rowPointsConvergeWithin_iff_limitRow htime C κ _ x p).1 hp
  -- the limit time is `≤ -1`
  have hp0 : (p.time : ℝ) < 0 := by
    have hle : ∀ i, t (φ (κ i)) ≤ -1 := fun i => by
      have h1 := (hage (φ (κ i))).1
      rw [htime] at h1
      linarith
    have := le_of_tendsto' hp.tendsto_time hle
    linarith
  -- the window family along a far tail
  obtain ⟨M', _hlt', hS', W, hW0, hWc, hWk⟩ :=
    limitRowAlongWindowFamily (E := E) A hrows.limitRow hlim φ R
      (hrows.rowSlabCorrespondenceToLimitRow htime C) hZ κ hκ _ x p hp0 hpL
  have hZ' := isLimitRowSlabLimit_subseq hZ hκ
  -- the radius floor along the window family
  have hfloor : ∀ j, ENNReal.ofReal ρ ≤ curvatureRadius (hrows.limitRow ((φ ∘ κ) (j + M'))).S
      (limitRowWindowRowPoint hrows.limitRow (φ ∘ κ) R M' ((p.time : ℝ) - 1) j (W (some j)))
      ((hrows.limitRow ((φ ∘ κ) (j + M'))).T + (W (some j)).time) := fun j => by
    have hT : (X (φ (κ (j + M')))).time + ((W (some j)).time : ℝ) = t (φ (κ (j + M'))) := by
      rw [htime, zero_add]
      exact (hWk j).1
    have h := (hx (j + M')).trans
      (hrows.curvatureRadius_le_limitRow (φ (κ (j + M'))) (x (j + M')) _)
    rw [← hT, ← (hWk j).2] at h
    exact h
  obtain ⟨r, α, hr, hα, hc⟩ := limitRowWindowChartRealization A hrows.limitRow hlim (φ ∘ κ) R
    (thm1528SubseqCorrespondence hrows.limitRow φ R
      (hrows.rowSlabCorrespondenceToLimitRow htime C) κ) hZ' ((p.time : ℝ) - 1) M' hS' W hWc
    (lt_of_lt_of_le (ENNReal.ofReal_pos.2 hρ)
      (le_liminf_of_le (by isBoundedDefault) (Eventually.of_forall hfloor)))
  have hIn : ∀ o,
      (limitRowWindow hrows.limitRow (φ ∘ κ) R M' ((p.time : ℝ) - 1) o).times.Nontrivial :=
    fun o => hS'.nontrivial_times o ⟨(W o).time, (W o).time.2⟩
  -- `ℛ*` of the window, then `ℛ`
  have hsm := isSmoothAt_of_eventually_chart_bounds (hI := hS'.ordConnected_times) (hIn := hIn)
    (hcompat := hS'.regularPartsCompatible') W hWc (limitRowWindow_htop (W none)) hr hα hc
  have hreg := (lemma923_chart_uniform_bounded hS' hS'.ordConnected_times hIn
    hS'.regularPartsCompatible' (W none) hsm (limitRowWindow_htop (W none))).1
  have hRp := selbr_window_regular hR hreg
  rw [hW0] at hRp
  exact hRp

/-- The instance at `(k, Δ) = (2, 2)` for `E = ℝ⁴`. -/
theorem rowSliceGoodLimitRegular_two_two :
    RowSliceGoodLimitRegularStatement.{u} (EuclideanSpace ℝ (Fin 4)) 2 2 :=
  rowSliceGoodLimitRegular

/-- The instance at `(k, Δ) = (1, 3)` for `E = ℝ⁴`. -/
theorem rowSliceGoodLimitRegular_one_three :
    RowSliceGoodLimitRegularStatement.{u} (EuclideanSpace ℝ (Fin 4)) 1 3 :=
  rowSliceGoodLimitRegular

end RicciFlow.Bamler.Structure
