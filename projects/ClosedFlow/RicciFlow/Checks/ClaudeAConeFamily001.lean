/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoConeFamily

/-! PaperLean type and axiom check for the cone family of Prop 16.1 over its chart and
mass children. -/

set_option autoImplicit false

open RicciFlow.Bamler.Structure

#check @codimTwoConeFamilyGen_of_children
#print axioms codimTwoConeFamilyGen_of_children
#print axioms CodimTwoBadRowGen.unitEntropy_mem
#print axioms CodimTwoBadRowGen.exists_unitEntropy_subseq
