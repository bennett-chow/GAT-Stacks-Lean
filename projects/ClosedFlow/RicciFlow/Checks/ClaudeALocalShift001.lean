/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredRowKernelLocalShiftProof

/-! Axiom audit of the closure of `CentredRowKernelLocalShiftStatement` (α2b) over the open
child (α2b-i) `CentredRowMapLocalDistanceStatement` and the proved row lemmas.
Bamler III, arXiv:2009.03243v2. -/

set_option autoImplicit false

open RicciFlow.Bamler.Structure

#check @CentredRowMapLocalDistanceStatement
#check @CentredRowKernelLocalShiftStatement
#check @centredRowKernelLocalShift_of_mapDistance
#print axioms CentredPastRows.limitRow_splittingStart_eq_ls
#print axioms CentredPastRows.conjugateKernelProbability_eq_limitRow_ls
#print axioms CentredPastRows.rowTwoPoint_wasserstein_le_ls
#print axioms centredRowKernelLocalShift_of_mapDistance
