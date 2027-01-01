/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1560CutoffMassMoving
import RicciFlow.Bamler.Structure.Thm1560CutoffTransportMovingProof

/-! # Axiom check for the moving-base cutoff mass bound of Claim 15.65 -/

set_option autoImplicit false

#print axioms RicciFlow.Bamler.Structure.exists_base_point_time_zero
#print axioms RicciFlow.Bamler.Structure.thm1560LimitGaussianUpper_of_pStar
#print axioms RicciFlow.Bamler.Structure.thm1560KernelSuperlevelPStarMoving
#print axioms RicciFlow.Bamler.Structure.thm1560BackwardCutoffMass_of_moving
#print axioms RicciFlow.Bamler.Structure.thm1560BackwardCutoffMass_of_pStar
#print axioms RicciFlow.Bamler.Structure.ofReal_mul_ofReal_le_ofReal_mul
#print axioms RicciFlow.Bamler.Structure.thm1560CutoffTransportMoving
#print axioms RicciFlow.Bamler.Structure.thm1560BackwardCutoffMass_of_transportChildren
