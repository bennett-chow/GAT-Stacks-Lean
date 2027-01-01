/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ConeLimitRowEntropyFloor

/-! PaperLean type and axiom check for the row entropy floor on cone-limit shells. -/

open RicciFlow.Bamler.Structure

#check @rowEntropyFloor
#print axioms rowEntropyFloor
#print axioms ClosedUnitRicciSource.entropy_floor_of_tenth_scale
#print axioms SplitStaticLimit.potential_lt_of_mem_shell
