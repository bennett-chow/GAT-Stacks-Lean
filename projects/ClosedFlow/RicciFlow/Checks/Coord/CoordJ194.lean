/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredChartFamilyCoordSupGenSplit

/-! # Axiom check J194: the coordinate sup bound in dimension `n`, over one row child

`CentredChartFamilyCoordSupGenSplit.lean`: the window-`a` statement
`CentredWindowChartCoordSupStatementGen` and the chart-family child
`CentredChartFamilyCoordSupStatementGen` (its `a = -1` case) over
`CentredWindowRowPoleKernelBoundStatementGen`; the HE control for `d` coordinates and the pole
shift in any dimension are proved.
-/

set_option autoImplicit false

#print axioms RicciFlow.Bamler.Structure.ClosedUnitRicciSource.abs_centredCoord_le_winHEGen
#print axioms RicciFlow.Bamler.Structure.centredPoleHalfShiftGen_wasserstein_le
#print axioms RicciFlow.Bamler.Structure.centredPoleShiftGen_window_le
#print axioms RicciFlow.Bamler.Structure.centredWindowChartPStarRadiusGen_of_rowBound
#print axioms RicciFlow.Bamler.Structure.centredWindowChartCoordSupGen_of_rowBound
#print axioms RicciFlow.Bamler.Structure.centredChartFamilyCoordSupGen_of_window
#print axioms RicciFlow.Bamler.Structure.centredChartFamilyCoordSupGen_of_rowBound
