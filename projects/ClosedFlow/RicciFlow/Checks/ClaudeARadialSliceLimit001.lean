/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoRadialSliceLimit

/-! PaperLean type and axiom check for the radial slice limit over its children. -/

set_option autoImplicit false

open RicciFlow.Bamler.Structure

#check @hessTensorAt_ne_zero_of_eq
#print axioms hessTensorAt_ne_zero_of_eq
#check @codimTwoRadialSliceLimit_of_children
#print axioms codimTwoRadialSliceLimit_of_children
