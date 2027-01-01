/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoConeLimitCompatibleProof

/-! Axiom audit of the limit-compatible at-age charts (`LimitCompatible` supplied over the
slice-of-glued-maps child and the cone theorem) and of the `∂_t`-orbit clause. -/

set_option autoImplicit false

open RicciFlow.Bamler.Structure

#print axioms regularChart_toSpaceTime_mem_regularPart
#print axioms mem_limitRowStar_of_mem_regularPart
#print axioms codimTwoConeRadialChartsAtAgeGen_of_compat
#print axioms codimTwoConeRadialChartsAtAgeCompatGen_of_children
