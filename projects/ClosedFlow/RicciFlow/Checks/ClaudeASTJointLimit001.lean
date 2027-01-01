/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.SpaceTimeCoordJointLimitProof

/-! Axiom audit (Claude A): the joint limit of a space-time coordinate family
(`SpaceTimeCoordJointLimitProof.lean`), its helpers, and the space-time slice node it closes. -/

set_option autoImplicit false

#print axioms RicciFlow.Bamler.Structure.mapCInfConvergenceOnCompacts_of_local
#print axioms RicciFlow.Bamler.Structure.contDiffAt_chartChange_prod
#print axioms RicciFlow.Bamler.Structure.contMDiffAt_of_contDiffAt_chart_prod
#print axioms RicciFlow.Bamler.Structure.SpaceTimeCoordFamily.eventually_contDiffOn_chart
#print axioms RicciFlow.Bamler.Structure.spaceTimeCoordJointLimit
