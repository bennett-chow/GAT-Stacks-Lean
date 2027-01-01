/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoSliceWindowChildrenProof

/-! Axiom audit of the children of the window slice-glue identification
(`CodimTwoSliceWindowChildrenProof.lean`). -/

set_option autoImplicit false

open RicciFlow.Bamler.Structure

#print axioms codimTwoSliceGluePullbackMetric
#print axioms eqOn_of_mapCInfConvergenceOnCompacts_const
#print axioms SliceConvergence.functionLimit_const_eq
