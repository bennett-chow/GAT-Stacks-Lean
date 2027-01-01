/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitWindowGradientLinesGenSplit

/-! # Axiom check for J92 (`CentredLimitWindowGradientLinesGenSplit`) -/

open RicciFlow.Bamler.Structure
open RicciFlow.Bamler.Structure.CentredLimitWindowGradientLinesGenSplit

#print axioms centredLimitWindowGradientLinesGen'_of_spacetimeSplitting
#print axioms exists_sliceManifold_liftGen
#print axioms mem_windowSlicePointsGen_of_action
#print axioms mem_pastRegularPartGen
#print axioms lipschitzWith_singleGen
#print axioms centredLimitSpacetimeSplittingGen_of_children
#print axioms centredLimitWindowGradientLinesGen'_of_splittingChildren
#print axioms CentredLimitPointTieAtGen.of_tail
