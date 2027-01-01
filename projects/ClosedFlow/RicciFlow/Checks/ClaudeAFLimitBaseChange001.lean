/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.FLimitBaseChange
import RicciFlow.Bamler.Structure.CentredBaseChangeFlowIsometryChildren

/-! # Axiom audit: `FLimitBaseChange` and `CentredBaseChangeFlowIsometryChildren` -/

set_option autoImplicit false

#print axioms Bamler.MetricFlowPair.repointed_times
#print axioms Bamler.MetricFlowPair.ConvergesWithinOnCompacts.repointed
#print axioms Bamler.MetricFlowPair.fLimitChangeBasepoint
#print axioms Bamler.MetricFlowPair.exists_flowIsometry_restrict_open
#print axioms Bamler.MetricFlowPair.fLimitUniqueIsometry
#print axioms RicciFlow.Bamler.Structure.mem_baseChangeTimes_iff
#print axioms RicciFlow.Bamler.Structure.baseChangeTimes_eq
#print axioms RicciFlow.Bamler.Structure.centredBaseChangeFlowIsometry_of_children
