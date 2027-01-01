/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredSplitStaticFiberLimitAssemblyGenProof

/-! # Axiom check J40: hLim-Gen child Asm (the fiber-limit assembly, dimension `n`)

`centredSplitStaticFiberLimitAssemblyGen` proves
`CentredSplitStaticFiberLimitAssemblyStatementGen E n` for every `n` (port of the dimension-four
assembly); `centredSplitStaticLimitGen_of_core_forward_blowDown` is hLim-Gen child 1 with child
Asm discharged.
-/

set_option autoImplicit false

open RicciFlow.Bamler.Structure in
#print axioms ClosedUnitRicciSource.curvature_le_of_shiftedInitialGeometry_gen
#print axioms RicciFlow.Bamler.Structure.centredSplitStaticFiberLimitAssemblyGen
#print axioms RicciFlow.Bamler.Structure.centredSplitStaticLimitGen_of_core_forward_blowDown
