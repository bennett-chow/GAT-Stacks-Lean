/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredFlatWindowLocalGeometryProof

/-! Axiom audit (Claude A): the primed local geometry child of the chart windows
(`CentredFlatWindowLocalGeometryPrime.lean`, rows regular on `[Tᵢ - 1, Tᵢ + 1]`), its two
consumers, and its proof (`CentredFlatWindowLocalGeometryProof.lean`). -/

set_option autoImplicit false

#print axioms RicciFlow.Bamler.Structure.centredChartWindowPStar_of_localGeometry'
#print axioms RicciFlow.Bamler.Structure.centredChartWindowPStarLinear_of_localGeometry'
#print axioms RicciFlow.Bamler.Structure.ricNormJet_svJ0
#print axioms RicciFlow.Bamler.Structure.inner_single_one_single_one
#print axioms RicciFlow.Bamler.Structure.chartDefect_eq_inner
#print axioms RicciFlow.Bamler.Structure.FlatWindowConverges.uniform_slice
#print axioms RicciFlow.Bamler.Structure.centredFlatWindowLocalGeometry'
#print axioms RicciFlow.Bamler.Structure.ClosedUnitRicciSource.edist_chart_le
#print axioms RicciFlow.Bamler.Structure.ClosedUnitRicciSource.sqrt_normSq_ricci_chart_le_one
#print axioms RicciFlow.Bamler.Structure.exists_localGeometry_constants
