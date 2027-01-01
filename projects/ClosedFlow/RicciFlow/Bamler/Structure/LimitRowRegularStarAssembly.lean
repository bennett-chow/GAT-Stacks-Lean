/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowRegularStarRadius
import RicciFlow.Bamler.Structure.LimitRowRegularStarParabolic
import RicciFlow.Bamler.Structure.BadRowWindowRadius

/-! # `R ⊆ R*` as one child chain over limit rows

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Corollary `Cor_RRstar_RR` (l.5264),
stated in the limit-row setting `subsec_setup_limit`. The limit-row form is the general one:
a bad row is a limit row (`CodimTwoBadRowGen.toLimitRow`), its slab pair is the slab pair of
that limit row (`CodimTwoBadRowGen.toLimitRow_slabPair`, definitional), a bad-row slab limit
is a limit-row slab limit (`isLimitRowSlabLimit_of_isBadRowSlabLimit`), and the bad-row
windows are definitionally the limit-row windows of `fun i => (X i).toLimitRow`.

* `limitRowRegularStar_of_children`: `LimitRowRegularStarStatement E` over the two
  remaining children `LimitRowWindowNashTransferStatement E` (`Thm_NN_in_limit` (a), (c))
  and `LimitRowWindowRowChartStatement E` (one row chart; model change `E → ℝ^{dim E}`).
  The P-star step is proved (`limitRowWindowParabolicNeighborhood`).
* `badRowRegularStar_of_limitRow`: `BadRowRegularStarStatement E n` from the limit-row form.
* `badRowWindowNashTransfer_of_limitRow`, `badRowWindowRowChart_of_limitRow`: the bad-row
  children from the limit-row children, so each deep fact is stated once.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Bamler.Entropy RicciFlow.Bamler.Volume
open scoped Topology ENNReal NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **`Cor_RRstar_RR`, `R ⊆ R*` on limit rows, closed over the Nash-entropy transfer and
the row-chart children.** -/
theorem limitRowRegularStar_of_children
    (hnash : LimitRowWindowNashTransferStatement.{u} E)
    (hchart : LimitRowWindowRowChartStatement.{u} E) :
    LimitRowRegularStarStatement.{u} E :=
  limitRowRegularStar_of_radiusTransfer (limitRowWindowRadiusTransfer_of_nashTransfer hnash)
    (limitRowWindowChartRealization_of_children hchart limitRowWindowParabolicNeighborhood)

/-- **`R ⊆ R*` on bad rows from the limit-row form.** The bad-row windows are the limit-row
windows of the underlying limit rows. -/
theorem badRowRegularStar_of_limitRow {n : ℕ} (hstar : LimitRowRegularStarStatement.{u} E) :
    BadRowRegularStarStatement.{u} E n := by
  intro _ _ Y X hlim φ R C hX a M hS hI hIn hcompat
  exact hstar Y (fun i => (X i).toLimitRow) hlim φ R C
    (isLimitRowSlabLimit_of_isBadRowSlabLimit hX) a M hS hI hIn hcompat

/-- **`R ⊆ R*` on bad rows over the limit-row children.** -/
theorem badRowRegularStar_of_limitRowChildren {n : ℕ}
    (hnash : LimitRowWindowNashTransferStatement.{u} E)
    (hchart : LimitRowWindowRowChartStatement.{u} E) :
    BadRowRegularStarStatement.{u} E n :=
  badRowRegularStar_of_limitRow (limitRowRegularStar_of_children hnash hchart)

/-- The bad-row Nash-entropy transfer is the limit-row one on the underlying limit rows. -/
theorem badRowWindowNashTransfer_of_limitRow {n : ℕ}
    (hnash : LimitRowWindowNashTransferStatement.{u} E) :
    BadRowWindowNashTransferStatement.{u} E n := by
  intro _ _ Y X hlim φ R C hX a M hS W hW hconv
  exact hnash Y (fun i => (X i).toLimitRow) hlim φ R C
    (isLimitRowSlabLimit_of_isBadRowSlabLimit hX) a M hS W hW hconv

/-- The bad-row row chart is the limit-row one on the underlying limit rows. -/
theorem badRowWindowRowChart_of_limitRow (hchart : LimitRowWindowRowChartStatement.{u} E) :
    BadRowWindowRowChartStatement.{u} E := by
  intro _ n Y X φ R M a k z ρ B hρ hcurv hwin hstart hN
  exact hchart (fun i => (X i).toLimitRow) φ R M a k z ρ B hρ hcurv hwin hstart hN

end RicciFlow.Bamler.Structure
