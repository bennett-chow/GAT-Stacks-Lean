/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitWindowLinesFromSplitting

/-! Axiom audit (Claude A): (α2a′) `CentredLimitWindowGradientLinesStatement'` and (γ1a)
`CentredWindowLimitLinesStatement` from the spacetime splitting node
`CentredLimitSpacetimeSplittingStatement` (Bamler III arXiv:2009.03243v2, `RF-30-arxiv-2.tex`,
proof of `Lem_improve_rrm_10`, line 7131). -/

set_option autoImplicit false

#check @RicciFlow.Bamler.Structure.centredLimitWindowGradientLines'_of_spacetimeSplitting
#check @RicciFlow.Bamler.Structure.centredWindowLimitLines_of_spacetimeSplitting
#print axioms RicciFlow.Bamler.Structure.CentredLimitWindowLinesFromSplitting.mem_pastRegularPart
#print axioms RicciFlow.Bamler.Structure.CentredLimitWindowLinesFromSplitting.lipschitzWith_single
#print axioms
  RicciFlow.Bamler.Structure.CentredLimitWindowLinesFromSplitting.exists_sliceManifold_lift
#print axioms
  RicciFlow.Bamler.Structure.CentredLimitWindowLinesFromSplitting.mem_windowSlicePoints_of_action
#print axioms RicciFlow.Bamler.Structure.CentredLimitWindowLinesFromSplitting.pointsConvergeComp
#print axioms RicciFlow.Bamler.Structure.centredLimitWindowGradientLines'_of_spacetimeSplitting
#print axioms RicciFlow.Bamler.Structure.centredWindowLimitLines_of_spacetimeSplitting
#print axioms RicciFlow.Bamler.Structure.calibratedLineIntegralCurve
