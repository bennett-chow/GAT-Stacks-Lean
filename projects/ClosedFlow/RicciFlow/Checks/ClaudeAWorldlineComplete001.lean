/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoRegularWorldlineCompleteProof

/-! # Audit (Claude A): worldline completeness of the codimension-two static limit

`CodimTwoRegularWorldlineCompleteProof` (Bamler III, `RF-30-arxiv-2.tex`, l.5826–5829).
-/

set_option autoImplicit false

open RicciFlow.Bamler.Structure

#print axioms survivalTimes_mem_nhds_of_mem
#print axioms mem_of_no_first_exit
#print axioms codimTwo_ricciEnergyVanishes
#print axioms codimTwoWorldline_forward
#print axioms codimTwoRegularWorldlineComplete_of_children
#print axioms codimTwoRegularWorldlineComplete_of_singularSliceNull
#print axioms codimTwoRegularPointStaticChart_of_worldlineChildren
