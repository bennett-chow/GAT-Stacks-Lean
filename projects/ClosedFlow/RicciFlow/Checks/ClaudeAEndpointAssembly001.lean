/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.OriginalStoppingPairEndpointAssembly
import RicciFlow.Bamler.Structure.ScalarStoppingStaticityGeneral

/-! PaperLean type and axiom check for the endpoint assembly and general staticity. -/

open RicciFlow.Bamler.Structure

#check @originalStoppingPairEndpoint_of_gram_improvement
#print axioms originalStoppingPairEndpoint_of_gram_improvement
#print axioms weak_branch_of_closed_endpoint_and_strict_improvement
#print axioms half_age_prefix_lower_of_lowerTriangular_strong
#print axioms exists_unit_static_tolerance_of_two_coordinate_scalar_stopping_general
