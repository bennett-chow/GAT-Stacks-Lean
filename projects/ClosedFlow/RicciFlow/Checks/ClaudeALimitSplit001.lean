/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitFromStrongSplitting

/-! PaperLean axiom check for `Thm_limit_from_strong_splitting` (Bamler III, Thm15.50). -/

open RicciFlow.Bamler.Structure

#print axioms limitFromStrongSplitting_of_children
#print axioms codimTwoLimitRegularFlatGen_of_limitFromStrongSplitting
#print axioms LimitRow.eventually_gram_integral_le
