/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ClosedPastThreeSplitRegularityNoExtension

/-! PaperLean type and axiom check for Prop 16.1 in the receiver frame without the
pole extension child. -/

open RicciFlow.Bamler.Structure

#check @nativeCodimTwo_slab_bound'
#check @closedPastThreeSplitUnitRegularity_of_children'
#check @epsRegCodimTwoDomain_of_children'
#check @workingAssumptionTwo_of_codimTwo_children'
#check @closedPastThreeSplitUnitRegularity_euclidean_of_children'
#print axioms nativeCodimTwo_slab_bound'
#print axioms closedPastThreeSplitUnitRegularity_of_children'
#print axioms epsRegCodimTwoDomain_of_children'
#print axioms workingAssumptionTwo_of_codimTwo_children'
#print axioms closedPastThreeSplitUnitRegularity_euclidean_of_children'
#print axioms isRicciFlowOn_of_isOpen_subset_regular
#print axioms parabolicBoundRadius_le_of_left_closure
