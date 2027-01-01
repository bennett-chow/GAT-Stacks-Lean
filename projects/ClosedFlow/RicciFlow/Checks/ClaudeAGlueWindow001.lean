/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoSliceGlueIdentifyWindowProof

/-! # Axiom audit for `CodimTwoSliceGlueIdentifyWindowProof.lean` -/

set_option autoImplicit false

open RicciFlow.Bamler.Structure

#print axioms IsRegularSliceIsometricPatch.time_eq
#print axioms continuous_of_isRegularSliceIsometricPatch
#print axioms codimTwoSliceGlueIdentifyWindow_of_children
