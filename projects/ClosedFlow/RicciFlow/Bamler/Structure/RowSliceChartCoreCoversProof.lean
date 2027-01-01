/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ConeLimitRowSliceGoodPoints
import RicciFlow.Bamler.Structure.ConeLimitRowSlicePresentation

/-! # The covering child and the row-slice presentation over their open leaves

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Thm_limit_from_almost_cone`
(l.5742); Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence`
(Theorem 9.31), `Thm_compactness_sequence_pts` (journal Theorem 6.20) and
`Thm_conv_parab_nbhd` (Theorem 9.58).

Composition only, generic in `(k, Δ)`:

* `rowSliceChartCovers_of_leaves`: the frozen `RowSliceChartCoversStatement E k Δ` over
  `RowSlicePointKernelLimitStatement E k Δ` and `RowSliceCoreLocalChartsStatement E k Δ`,
  through the reductions `rowSliceGoodPointsSubconverge_of_pointKernelLimit`
  (`ConeLimitRowSliceGoodPoints.lean`) and `rowSliceChartCovers_of_children`
  (`ConeLimitRowSliceChartCovers.lean`);
* `rowSliceDiagonalCharts_of_leaves`, `rowSlicePresentation_of_leaves`: the diagonal charts
  and the presentation over the chart core and those two leaves;
* the instances at `(k, Δ) = (2, 2)` and `(1, 3)` for `E = ℝ⁴`.

The chart core `RowSliceChartCoreStatement E k Δ` is not reduced here; it stays a leaf.
-/

set_option autoImplicit false
universe u
namespace RicciFlow.Bamler.Structure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The covering child over its two leaves**, generic in `(k, Δ)`. -/
theorem rowSliceChartCovers_of_leaves {k Δ : ℕ}
    (hker : RowSlicePointKernelLimitStatement.{u} E k Δ)
    (hloc : RowSliceCoreLocalChartsStatement.{u} E k Δ) :
    RowSliceChartCoversStatement.{u} E k Δ :=
  rowSliceChartCovers_of_children (rowSliceGoodPointsSubconverge_of_pointKernelLimit hker) hloc

/-- **The diagonal charts over the chart core and the two covering leaves.** -/
theorem rowSliceDiagonalCharts_of_leaves {k Δ : ℕ}
    (hcore : RowSliceChartCoreStatement.{u} E k Δ)
    (hker : RowSlicePointKernelLimitStatement.{u} E k Δ)
    (hloc : RowSliceCoreLocalChartsStatement.{u} E k Δ) :
    RowSliceDiagonalChartsStatement.{u} E k Δ :=
  rowSliceDiagonalCharts_of_children hcore (rowSliceChartCovers_of_leaves hker hloc)

/-- **The row-slice presentation over the chart core and the two covering leaves.** -/
theorem rowSlicePresentation_of_leaves {k Δ : ℕ}
    (hcore : RowSliceChartCoreStatement.{u} E k Δ)
    (hker : RowSlicePointKernelLimitStatement.{u} E k Δ)
    (hloc : RowSliceCoreLocalChartsStatement.{u} E k Δ) :
    RowSlicePresentationStatement.{u} E k Δ :=
  rowSlicePresentation_of_diagonalCharts (rowSliceDiagonalCharts_of_leaves hcore hker hloc)

/-! ## The two instances used downstream (`E = ℝ⁴`) -/

/-- The covering child at `(k, Δ) = (2, 2)`. -/
theorem rowSliceChartCovers_two_two
    (hker : RowSlicePointKernelLimitStatement.{u} (EuclideanSpace ℝ (Fin 4)) 2 2)
    (hloc : RowSliceCoreLocalChartsStatement.{u} (EuclideanSpace ℝ (Fin 4)) 2 2) :
    RowSliceChartCoversStatement.{u} (EuclideanSpace ℝ (Fin 4)) 2 2 :=
  rowSliceChartCovers_of_leaves hker hloc

/-- The covering child at `(k, Δ) = (1, 3)`. -/
theorem rowSliceChartCovers_one_three
    (hker : RowSlicePointKernelLimitStatement.{u} (EuclideanSpace ℝ (Fin 4)) 1 3)
    (hloc : RowSliceCoreLocalChartsStatement.{u} (EuclideanSpace ℝ (Fin 4)) 1 3) :
    RowSliceChartCoversStatement.{u} (EuclideanSpace ℝ (Fin 4)) 1 3 :=
  rowSliceChartCovers_of_leaves hker hloc

/-- The presentation at `(k, Δ) = (2, 2)`, the input `hpres` of
`splitConeLimitStatement_two_one_two_of_children`. -/
theorem rowSlicePresentation_two_two
    (hcore : RowSliceChartCoreStatement.{u} (EuclideanSpace ℝ (Fin 4)) 2 2)
    (hker : RowSlicePointKernelLimitStatement.{u} (EuclideanSpace ℝ (Fin 4)) 2 2)
    (hloc : RowSliceCoreLocalChartsStatement.{u} (EuclideanSpace ℝ (Fin 4)) 2 2) :
    RowSlicePresentationStatement.{u} (EuclideanSpace ℝ (Fin 4)) 2 2 :=
  rowSlicePresentation_of_leaves hcore hker hloc

/-- The presentation at `(k, Δ) = (1, 3)`, as used by the `hBoot` leaves. -/
theorem rowSlicePresentation_one_three
    (hcore : RowSliceChartCoreStatement.{u} (EuclideanSpace ℝ (Fin 4)) 1 3)
    (hker : RowSlicePointKernelLimitStatement.{u} (EuclideanSpace ℝ (Fin 4)) 1 3)
    (hloc : RowSliceCoreLocalChartsStatement.{u} (EuclideanSpace ℝ (Fin 4)) 1 3) :
    RowSlicePresentationStatement.{u} (EuclideanSpace ℝ (Fin 4)) 1 3 :=
  rowSlicePresentation_of_leaves hcore hker hloc

end RicciFlow.Bamler.Structure
