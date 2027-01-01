/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.FlatIsometricActionGeneratorChildren

/-! Axiom audit (Claude A): (β1a-1) `FlatIsometricActionGeneratorStatement` closed over named
children (Bamler III arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`,
line 7138). -/

set_option autoImplicit false

#check @RicciFlow.Bamler.Structure.FlatChartDistanceStatement
#check @RicciFlow.Bamler.Structure.LocalMazurUlamStatement
#check @RicciFlow.Bamler.Structure.FlatIsometricActionOrbitDifferentiableStatement
#check @RicciFlow.Bamler.Structure.FlatIsometricActionVelocitySmoothStatement
#check @RicciFlow.Bamler.Structure.flatIsometricActionVelocity
#print axioms RicciFlow.Bamler.Structure.flatIsometricActionGenerator_of_children
