/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowImageWorldlineStaticProof

/-! Axiom audit (Claude A): `LimitRowImageWorldlineStaticStatement` and
`LimitRowImageWorldlineCloseStatement` (`LimitRowImageWorldlineStaticProof.lean`), with the
dependencies `limitRowGlueWorldlineChartField` and `limitRowWholePrimeDenseSpatialWorldline`. -/

set_option autoImplicit false

#check @RicciFlow.Bamler.Structure.limitRowImageWorldlineStatic
#print axioms RicciFlow.Bamler.Structure.limitRowImageWorldlineStatic
#check @RicciFlow.Bamler.Structure.limitRowImageWorldlineClose
#print axioms RicciFlow.Bamler.Structure.limitRowImageWorldlineClose
#print axioms RicciFlow.Bamler.Structure.iws_worldline_of_small_field
#print axioms RicciFlow.Bamler.Structure.limitRowGlueWorldlineChartField
#print axioms RicciFlow.Bamler.Structure.limitRowWholePrimeDenseSpatialWorldline
