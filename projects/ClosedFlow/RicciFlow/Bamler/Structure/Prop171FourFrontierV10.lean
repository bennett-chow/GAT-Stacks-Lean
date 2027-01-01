/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Prop171FourFrontierV9
import RicciFlow.Bamler.Structure.CentredLimitSliceFiberFloorProof

/-! # Proposition 17.1 at `n = 4`: the frontier after the slice fiber floor and chart cover

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Proposition 17.1.
`prop171Gen_four_of_tenLeaves` (`Prop171FourFrontierV9.lean`) takes the 7a-3 leaves `hfl`
(slice fiber floor) and `hcov` (slice component chart cover). Both are now proved over 7a-2
and 7a-4 (`centredLimitSliceFiberFloor_of_floorLimit`,
`centredLimitSliceComponentChartCover_of_identities`), and V9 proves those over the slice
child. So Proposition 17.1 at `n = 4` rests on the eight leaves below. -/

set_option autoImplicit false

namespace RicciFlow.Bamler.Structure

/-- **Proposition 17.1 at `n = 4` over the current eight leaves.** Owners: A for `hheat`,
`hcoeff` (7a-2 PDE), `hgrad` (7a-1), `hball`, `htube`, `hprop` (7a-3); C for `hprod`
(7b); B for `hDevWA`. -/
theorem prop171Gen_four_of_eightLeaves
    (hheat : CentredChartCoordHeatDriftStatement.{0} (EuclideanSpace ℝ (Fin 4)))
    (hcoeff : CentredChartCoordCoeffBoundStatement.{0} (EuclideanSpace ℝ (Fin 4)))
    (hgrad : CentredLimitSplitGradBoundStatement.{0} (EuclideanSpace ℝ (Fin 4)))
    (hball : SliceHalfRadiusBallChartStatement.{0})
    (htube : ParallelLevelTubeStatement.{0})
    (hprop : RetractionProperLevelStatement.{0})
    (hprod : CentredLimitFlatProductComponentStatement.{0} (EuclideanSpace ℝ (Fin 4)))
    (hDevWA : WeakBckwdsFlatDevelopmentWAStatement.{0} (EuclideanSpace ℝ (Fin 4))) :
    Prop171StatementGen.{0} 4 :=
  have hS := centredLimitTieSpaceTimeSlice_of_pdeLeaves hheat hcoeff
  have hid := centredLimitTieIdentities_of_slice hS
  prop171Gen_four_of_tenLeaves hheat hcoeff hgrad
    (centredLimitSliceFiberFloor_of_floorLimit (centredLimitFiberFloorLimit_of_slice hS) hid)
    (centredLimitSliceComponentChartCover_of_identities hid) hball htube hprop hprod hDevWA

end RicciFlow.Bamler.Structure
