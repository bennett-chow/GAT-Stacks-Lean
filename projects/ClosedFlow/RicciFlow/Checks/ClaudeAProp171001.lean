/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Prop171Assembly

/-! PaperLean type and axiom check for the Proposition 17.1 assembly and Corollary 17.2. -/

open RicciFlow.Bamler.Structure

#check @Prop171Statement
#check @OneSplitStaticRadiusBoundAllScales
#check @workingAssumptionFour_of_prop171
#print axioms workingAssumptionFour_of_prop171
#print axioms oneSplitStaticRadiusBoundAllScales_of_unit
#print axioms prop171_of_allScales_of_codimTwo
#print axioms prop171_of_unit
#print axioms workingAssumptionFour_of_unit
#print axioms unitOneSplitStaticRadiusBound_iff_prop171
#print axioms prop171_of_oriented_cone_charts_production
#print axioms workingAssumptionFour_of_oriented_cone_charts_production
