/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RowBridgeEntropyProof

/-! Axiom check for the row-bridge entropy bound at scale `1` (child (e)). -/

set_option autoImplicit false

open RicciFlow.Bamler.Structure

#print axioms rowBridgeEntropy
#print axioms rowBridgeEntropy_of_thm214Nash
#print axioms rowBridgeNashGap_of_thm214Nash
#print axioms pointedNash_scale_one_ge
#print axioms scalar_ge_neg_half_dim
