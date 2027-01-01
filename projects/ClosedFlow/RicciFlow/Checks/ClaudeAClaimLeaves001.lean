/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RowSliceClaimTailLeavesProof

/-! # Axiom check for the Claim staticity tails at level two -/

set_option autoImplicit false
open RicciFlow.Analysis.Heat.Evolving

#print axioms IsEvolvingHeatKernel.continuous_and_integral_conjugate_mean
#print axioms RicciFlow.Bamler.Structure.rowSliceClaimScalarMeanTailLevelTwo
#print axioms RicciFlow.Bamler.Structure.rowSliceClaimRicciEnergyTailLevelTwo
#print axioms RicciFlow.Bamler.Structure.rowSliceClaimTransportTailLevelTwo
#print axioms RicciFlow.Bamler.Structure.rowSliceClaimNashFloorLevelTwo
#print axioms RicciFlow.Bamler.Structure.rowSliceClaimGoodSetLevelTwo
#print axioms RicciFlow.Bamler.Structure.rowSliceClaimMeanDriftLevelTwo_of_children
#print axioms RicciFlow.Bamler.Structure.rowSliceRadiusClaimTailLevelTwo_of_boxChildren
