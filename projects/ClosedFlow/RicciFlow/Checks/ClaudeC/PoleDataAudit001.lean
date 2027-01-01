/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.NoncollapsedRFLimitPoleDataProof

/-! # PaperLean audit of the pole data over its two children

PaperLean evidence only; the official stages were not run, at the user's direction.
-/

set_option linter.style.longLine false

#check @RicciFlow.Bamler.Structure.noncollapsedRFLimitPoleData_of_children
#print axioms RicciFlow.Bamler.Structure.noncollapsedRFLimitPoleData_of_children
#print axioms RicciFlow.Bamler.Structure.NoncollapsedRFLimit.truncRadius_le_of_rad
#print axioms RicciFlow.Bamler.Structure.NoncollapsedRFLimit.truncRadius_min_eq
#print axioms RicciFlow.Bamler.Structure.parabolicBoundRadius_min_eq_of_window
#print axioms RicciFlow.Bamler.Structure.NoncollapsedRFLimit.curvatureRadius_truncSolution
#print axioms RicciFlow.Bamler.Structure.NoncollapsedRFLimit.interior_truncInterval_subset
