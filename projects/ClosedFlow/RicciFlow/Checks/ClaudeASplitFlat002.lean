/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.TwoSplitRicciFlatFlatnessProof

/-! # Axiom check for `TwoSplitRicciFlatFlatnessStatement` -/

#check (RicciFlow.Bamler.Structure.twoSplitRicciFlatFlatness :
  RicciFlow.Bamler.Structure.TwoSplitRicciFlatFlatnessStatement)
#print axioms RicciFlow.Bamler.Structure.exists_adapted_orthonormal_frame
#print axioms RicciFlow.Bamler.Structure.twoSplitRicciFlatFlatness
