/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoWorldlineEndpointReplacement

/-! Axiom audit (Claude A): the forward reach replacement of the worldline endpoint radius
floor (Bamler III, l.5826–5829) and its consumers. -/

set_option autoImplicit false

#print axioms RicciFlow.Bamler.Structure.CodimTwoWorldlineForwardReachStatementGen
#print axioms RicciFlow.Bamler.Structure.codimTwoWorldlineForwardReach_of_radiusFloor
#print axioms RicciFlow.Bamler.Structure.codimTwoWorldlineForwardDeath_of_forwardReach
#print axioms RicciFlow.Bamler.Structure.codimTwoWorldline_forward_of_forwardReach
#print axioms RicciFlow.Bamler.Structure.codimTwoBadRowRegularSliceNonemptyStatic_of_forwardReach
#print axioms RicciFlow.Bamler.Structure.codimTwoRegularSliceConeDataAtAge_of_forwardReach
#print axioms RicciFlow.Bamler.Structure.codimTwoRegularWorldlineComplete_of_backwardReach
