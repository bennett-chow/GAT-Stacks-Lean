/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoSliceGlueConstChi

/-! # Axiom check: the constant-`χ` defect of the unprimed transfer clauses

A function limit along a constant index is an exact identity, and the unprimed window
statement forces `L'.chart` into the range of the glued maps at every index and every point.
The explicit counterexample instance is paper-level (see the module docstring). -/

set_option autoImplicit false

#print axioms RicciFlow.Bamler.Structure.SliceConvergence.functionLimit_const_iff
#print axioms RicciFlow.Bamler.Structure.SliceConvergence.range_subset_of_transfer
#print axioms RicciFlow.Bamler.Structure.codimTwoSliceGlueIdentifyWindow_range_subset
