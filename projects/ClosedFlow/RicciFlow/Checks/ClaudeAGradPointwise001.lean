/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitSplitGradPointwiseProof

/-! Axiom audit (Claude A): the pointwise gradient bound on row balls over the space-time chart
family (`CentredLimitSplitGradPointwiseProof.lean`), Bamler III arXiv:2009.03243v2. -/

set_option autoImplicit false

#print axioms RicciFlow.Bamler.Structure.abs_mvfderiv_le_of_pullbackLower
#print axioms RicciFlow.Bamler.Structure.centredLimitSplitGradPointwise_of_chartFamily
#print axioms RicciFlow.Bamler.Structure.centredLimitSplitGradPointwise_of_jetBound
#print axioms RicciFlow.Bamler.Structure.centredLimitSplitGradBound_of_chartFamily
#print axioms RicciFlow.Bamler.Structure.centredLimitSplitGradBound_of_jetBound
