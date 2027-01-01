/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RowSliceGenChartsProof
import RicciFlow.Bamler.Structure.RowSliceGenRegularCoreKids
import RicciFlow.Bamler.Structure.RowSliceGenRegularConvergenceGlue
import RicciFlow.Bamler.Structure.RowSliceGenSliceDimClosed
import RicciFlow.Bamler.Structure.RowSliceGoodLimitRegularGenBridge
import RicciFlow.Bamler.Structure.RowSliceGenChartBallsKids
import RicciFlow.Bamler.Structure.RowSliceGenChartRadiusProof
import RicciFlow.Bamler.Structure.RowSliceGoodPointsFloorRoute
import RicciFlow.Bamler.Structure.RowSliceGenGlueAlongTendstoStar
import RicciFlow.Bamler.Structure.LimitRowGlueFloorsClosed
import RicciFlow.Bamler.Structure.RowSliceGenGluePotentialTestsDensityProof
import RicciFlow.Bamler.Structure.RowSliceGenGlueRicciBoundsProof
import RicciFlow.Bamler.Structure.RowSliceGenGlueRicciL2DecayProof
import RicciFlow.Bamler.Structure.RowSliceGlueSliceTransitionClosed

/-! # The dimension-`n` chart core and local charts, closed over Lane B's gluing core

`RowSliceChartCoreStatementGen'` (`hcore` of Lane C's Theorem 15.80 `Gen′` closings) and
`RowSliceCoreLocalChartsStatementGen'` (`hloc`) in every dimension `n`, over the single open
input `LimitRowGlueMapsCoreTendstoStatement' E` (Lane B's gluing core with point convergence,
Theorem 9.31). Every other leaf is proved:

* the good-limit regularity (`rowSliceGoodLimitRegularGen'`), the slice dimension
  (`rowSliceRegularSliceDimGen'`), the chart radius (`rowSliceCoreChartRadiusGen'_proved`),
  the good points closeness (`rowSliceGoodPointsCloseStatementGen'_floorRoute`);
* the regular convergence over the glue along-tendsto (B's core, the proved worldline child
  `limitRowGlueFloorsWorldline` and `limitRowRegularStar`), the glue metric (`Ricci` leaves) and
  the glue potential (slice transitions, `Ricci` leaves).
-/

set_option autoImplicit false

universe u uE

namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The dimension-`n` regular convergence over B's gluing core.** -/
theorem rowSliceRegularConvergenceGen'_of_glueCore {n k Δ : ℕ}
    (hB : LimitRowGlueMapsCoreTendstoStatement'.{u} E) :
    RowSliceRegularConvergenceStatementGen'.{u} E n k Δ :=
  rowSliceRegularConvergenceGen'_of_children
    (limitRowSpacetimeGlueAlongTendsto_of_core hB limitRowGlueFloorsWorldline)
    (rowSliceGlueMetricGen_of_ricciLeaves rowSliceGlueRicciBounds rowSliceGlueRicciL2Decay)
    (rowSliceGluePotentialGen_of_leaves rowSliceGlueSliceTransitionGen rowSliceGlueRicciBounds
      rowSliceGlueRicciL2Decay)

/-- **`hcore` in dimension `n`, over B's gluing core.** -/
theorem rowSliceChartCoreGen'_of_glueCore {n k Δ : ℕ}
    (hB : LimitRowGlueMapsCoreTendstoStatement'.{u} E) :
    RowSliceChartCoreStatementGen'.{u} E n k Δ :=
  rowSliceChartCoreStatementGen'_of_children rowSliceGoodLimitRegularGen'
    (rowSliceRegularCoreStatementGen'_of_children (rowSliceRegularConvergenceGen'_of_glueCore hB)
      rowSliceRegularSliceDimGen')

/-- **`hloc` in dimension `n`, unconditional.** -/
theorem rowSliceCoreLocalChartsGen' {n k Δ : ℕ} :
    RowSliceCoreLocalChartsStatementGen'.{u} E n k Δ :=
  rowSliceCoreLocalChartsStatementGen'_of_children
    (rowSliceCoreChartBallsStatementGen'_of_radius rowSliceCoreChartRadiusGen'_proved)
    rowSliceGoodPointsCloseStatementGen'_floorRoute

end RicciFlow.Bamler.Structure
