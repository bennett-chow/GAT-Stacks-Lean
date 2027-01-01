/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoAlmostStatic

/-! PaperLean type and axiom check for `Cl_eps_static` over its limit-step child. -/

open RicciFlow.Bamler.Structure

#check @codimTwoAlmostStatic_of_children
#print axioms codimTwoAlmostStatic_of_children
#print axioms CodimTwoBadRow.ricciEnergy_le
#print axioms CodimTwoBadRow.isAlmostStatic_of_scalar_average
#print axioms almostStatic_of_later_scalar_integral
#print axioms exists_tendsto_zero_eventually_of_forall
