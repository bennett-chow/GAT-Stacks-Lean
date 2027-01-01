/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.PastWindowOfSliceProof

/-! # Axiom check: from the slice to the past window

`pastWindowOfSlice` proves `PastWindowOfSliceStatement` (child 3 of
`centredPastFlatDevelopingCharts_of_children`): Hamilton's closed-window coordinate lemma
(`pastWindow_derivBound`), the `C⁰` estimate from the Ricci flow equation and the curvature
decay (`pastWindow_C0`), and interpolation on the convex box.
-/

set_option autoImplicit false

#print axioms RicciFlow.Bamler.Structure.pastWindow_derivBound
#print axioms RicciFlow.Bamler.Structure.pastWindow_C0
#print axioms RicciFlow.Bamler.Structure.pastWindowOfSlice
