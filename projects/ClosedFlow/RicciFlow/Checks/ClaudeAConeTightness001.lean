/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoConeTightness

/-! PaperLean type and axiom check for the cone-slice tightness child over its
children. -/

set_option autoImplicit false

open RicciFlow.Bamler.Structure

#check @codimTwoConeTightnessGen_of_children
#print axioms codimTwoConeTightnessGen_of_children
#print axioms exists_mem_Ioo_of_ae
#print axioms CodimTwoBadRowGen.kernel_lt_of_potential_gt
