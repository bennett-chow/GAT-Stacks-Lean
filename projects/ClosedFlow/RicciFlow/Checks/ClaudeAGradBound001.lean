/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitSplitGradBoundProof

/-! Axiom audit (Claude A): child (i-a) (`CentredLimitSplitGradBoundStatement`) over the open
pointwise gradient bound (`CentredLimitSplitGradBoundProof.lean`, Bamler III arXiv:2009.03243v2),
and the two proved helper facts. -/

set_option autoImplicit false

#print axioms RicciFlow.Bamler.Structure.abs_sub_le_mul_of_gradBound_edistBall
#print axioms RicciFlow.Bamler.Structure.centredSplitCoord_slice_contMDiff
#print axioms RicciFlow.Bamler.Structure.centredLimitSplitGradBound_of_children
