/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoRadialNullZeroSet

/-! PaperLean axiom check for the ported Hessian zero-set theorem and its consumer. -/

open RicciFlow.Geometry.Manifold in
#print axioms riemannianVolumeMeasure_zeroSet_eq_zero_of_hessTensorAt_ne_zero
#print axioms RicciFlow.Bamler.Structure.hessianZeroSetNull
#print axioms RicciFlow.Bamler.Structure.codimTwoRadialNullAtAgeGen_of_sliceLimit
