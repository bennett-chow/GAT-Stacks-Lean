/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredRowPoleKernelBoundChildren

/-! Axiom audit of the closure of `CentredRowPoleKernelBoundStatement` (α2) over its children
(α2a) and (α2b). Bamler III, arXiv:2009.03243v2. -/

set_option autoImplicit false

open RicciFlow.Bamler.Structure

#check @CentredRowPolePointKernelBoundStatement
#check @CentredRowKernelLocalShiftStatement
#check @centredRowPoleKernelBound_of_children
#print axioms centredRowPoleKernelBound_of_children
