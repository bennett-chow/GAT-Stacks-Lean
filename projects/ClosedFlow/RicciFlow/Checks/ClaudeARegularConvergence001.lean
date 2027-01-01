/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RowSliceGenRegularConvergenceGlue

/-! # Axiom audit: the dimension-`n` regular convergence child over the glued maps

Prints the axioms of `rowSliceRegularConvergenceGen'_of_children` (the frozen
`RowSliceRegularConvergenceStatementGen'` over three named children) and of
`limitRowSpacetimeGlueAlong_of_tendsto` (the first child implies Lane B's gluing child).
-/

set_option autoImplicit false

#print axioms RicciFlow.Bamler.Structure.rowSliceRegularConvergenceGen'_of_children
#print axioms RicciFlow.Bamler.Structure.limitRowSpacetimeGlueAlong_of_tendsto
