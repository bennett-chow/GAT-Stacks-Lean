/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.PullbackCoincidenceRigidityProof

/-! Check: coincidence rigidity with the dimension hypothesis (primed sibling). -/

set_option autoImplicit false

#check @RicciFlow.Bamler.Structure.PullbackCoincidenceRigidityStatement'
#check @RicciFlow.Bamler.Structure.centredPastFlatChartsInjOn_of_children'
#check @RicciFlow.Bamler.Structure.pullbackCoincidenceRigidity'_of_model
#check @RicciFlow.Bamler.Structure.pullbackCoincidenceRigidityModel_of_shortGeodesics
#print axioms RicciFlow.Bamler.Structure.centredPastFlatChartsInjOn_of_children'
#print axioms RicciFlow.Bamler.Structure.pullbackCoincidenceRigidity'_of_model
#print axioms RicciFlow.Bamler.Structure.pullbackCoincidenceRigidityModel_of_shortGeodesics
#check @RicciFlow.Bamler.Structure.rescaledShortGeodesics
#check @RicciFlow.Bamler.Structure.pullbackCoincidenceRigidity'
#print axioms RicciFlow.Bamler.Structure.pullbackCoincidenceRigidity'
