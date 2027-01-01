/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredFlatCorePStarProof

/-! # Axiom check: the `P*`-neighbourhood children of the flat core

`centredPolePStarCoordBound_of_linear` derives the per-`Λ` pole bound from the linear one.
`mem_kernelParabolicNeighborhood_of_local_ricci` is the generic transport into `P*`; the two
chart windows are closed over `CentredFlatWindowLocalGeometryStatement`.
-/

set_option autoImplicit false

#print axioms RicciFlow.Bamler.Structure.centredPolePStarCoordBound_of_linear
#print axioms RicciFlow.Bamler.Structure.mem_kernelParabolicNeighborhood_of_local_ricci
#print axioms RicciFlow.Bamler.Structure.centredChartWindowPStar_of_localGeometry
#print axioms RicciFlow.Bamler.Structure.centredChartWindowPStarLinear_of_localGeometry
