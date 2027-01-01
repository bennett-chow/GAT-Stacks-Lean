/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredChartCoordHeatDriftProof

/-! # Axiom check for the chart heat equation with the time-vector drift

Bamler III, arXiv:2009.03243v2, proof of `Lem_improve_rrm_10`.
-/

set_option autoImplicit false

#print axioms RicciFlow.Bamler.Structure.cchd_drift_algebra
#print axioms RicciFlow.Bamler.Structure.cchd_core
#print axioms RicciFlow.Bamler.Structure.cchd_window_slice
#print axioms RicciFlow.Bamler.Structure.cchd_window_read
#print axioms RicciFlow.Bamler.Structure.cchd_inner_congr
#print axioms RicciFlow.Bamler.Structure.centredChartCoordHeatDrift_of_children
#print axioms RicciFlow.Bamler.Structure.chartHeatTimeChain
#print axioms RicciFlow.Bamler.Structure.gramTimeVector
#print axioms RicciFlow.Bamler.Structure.movingSliceLaplacian
#print axioms RicciFlow.Bamler.Structure.centredChartCoordHeatDrift
