/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowRegularScaleWindowStageAssembly
import RicciFlow.Bamler.Structure.LimitRowRegularScaleWindowDensityBridge

/-! Axiom check for the shared stage capture, the window point assembly over `L1`, `L3`, `L4a′`,
`L4a′` over its children, the `L3` density bridge, and the consumed `limitRowGlueLocalDensity`,
`exists_parabolicStage` and `exists_stageIdentification`. -/

open RicciFlow.Bamler.Structure Bamler.MetricFlow.SmoothConvergence

#print axioms lrws_exists_stageIdentification
#print axioms exists_parabolicStage
#print axioms exists_stageIdentification
#print axioms limitRowRegularScaleWindowCapture'_of_windowPoint
#print axioms limitRowRegularScaleWindowPoint'_of_children
#print axioms limitRowRegularScaleWindowCapture'_of_children'
#print axioms limitRowRegularScalePointLimit'_of_windowChildren'
#print axioms limitRowRegularScaleWindowNbhdPoint'_of_children
#print axioms lrws_le_limitRowStarDensity_of_eventually
#print axioms limitRowGlueLocalDensity
