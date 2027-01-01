/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Prop173AreaAssembly
import RicciFlow.Bamler.Structure.Prop173Corollaries
import RicciFlow.Bamler.Structure.Prop173EveryScale

/-! PaperLean type and axiom check for the Prop 17.3 frontier and corollaries. -/

open RicciFlow.Bamler.Structure

#check @prop173_frontier
#check @prop173_of_areaSelector
#check @unitTwoSplitStaticRadiusBound_of_prop173
#check @twoSplitStaticRadiusBoundAllScales_of_prop173
#print axioms prop173_frontier
#print axioms prop173_of_areaSelector
#print axioms unitTwoSplitStaticRadiusBound_of_prop173
#print axioms twoSplitStaticRadiusBoundAllScales_of_prop173
#print axioms twoSplitInteriorPoleNormalization
#print axioms passingPointSplittingStatic
#print axioms twoSplitConeFiberPoints
