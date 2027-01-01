/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Heat.RicciFlowJointConvergence

/-! # Axiom check for joint smooth convergence of Ricci flows from spatial convergence -/

set_option autoImplicit false

open RicciFlow.Analysis.Heat.JointConvergence

#print axioms mapCInfConvergenceOnCompacts_of_derivativeTower
#print axioms toJet2_spatialJets
#print axioms fderiv_spatialJet_time
#print axioms hasFDerivAt_spatialJets
#print axioms mapCInfConvergenceOnCompacts_of_jetEvolution_spatial
#print axioms mapCInfConvergenceOnCompacts_of_ricciFlow_spatial
