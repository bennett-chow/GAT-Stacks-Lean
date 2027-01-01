/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoRadialNull

/-! PaperLean type and axiom check for the radial zero-set child over its children. -/

set_option autoImplicit false

open RicciFlow.Bamler.Structure

#print axioms mfderiv_eq_zero_of_nonneg_of_eq_zero
#check @codimTwoRadialNullAtAgeGen_of_children
#print axioms codimTwoRadialNullAtAgeGen_of_children
#print axioms RadialSliceLimit.limitMeasure_nonpos_eq_zero
#print axioms RadialSliceLimit.exists_isCompact_le_q
