/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredPastReachProof

/-! # Check: (S1′) over its window and reach children

Bamler III arXiv:2009.03243v2, Theorem 15.50 and lines 7127–7131.
-/

set_option autoImplicit false

#print axioms RicciFlow.Bamler.Structure.mem_window_natCeil
#print axioms RicciFlow.Bamler.Structure.CentredLimitPointTieAt.congr_index
#print axioms RicciFlow.Bamler.Structure.centredPastTiedLimit'_of_children
#print axioms RicciFlow.Bamler.Structure.centredPastReach
#print axioms RicciFlow.Bamler.Structure.centredPastTiedLimit'_of_window
