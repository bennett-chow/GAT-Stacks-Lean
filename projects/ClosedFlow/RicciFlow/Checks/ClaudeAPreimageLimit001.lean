/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoSlicePreimageLimitProof

/-! Check: the preimage-limit step (Bamler III, `RF-30-arxiv-2.tex`, lines 5800–5838). -/

set_option autoImplicit false

#print axioms RicciFlow.Analysis.Manifold.eventually_mem_image_of_mapCPConvergenceOn
#print axioms RicciFlow.Analysis.Manifold.LocalReadConvergence.eventually_exists_eq
#print axioms RicciFlow.Bamler.Structure.codimTwoSliceWindowPreimageLimit_of_children
#print axioms RicciFlow.Analysis.Manifold.localReadReparam
#print axioms RicciFlow.Bamler.Structure.codimTwoSliceWindowPreimageLimit_of_localLimit
