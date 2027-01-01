/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredPolePStarLinearBoundProof

/-! # Axiom check: the linear `P*` bound of the centred coordinates

`centredPolePStarLinearBound` proves `CentredPolePStarLinearBoundStatement`
(`Lem_splitting_map_HE_control_beyond`, `RF-30-arxiv-2.tex` l.6454) with no posited child.
`ClosedUnitRicciSource.abs_centredCoord_le_pstarLinear` is its one-row form and
`ClosedUnitRicciSource.isKernel_restrict` the slab restriction of the supplied kernel.
-/

set_option autoImplicit false

#print axioms RicciFlow.Bamler.Structure.ClosedUnitRicciSource.isKernel_restrict
#print axioms RicciFlow.Bamler.Structure.ClosedUnitRicciSource.abs_centredCoord_le_pstarLinear
#print axioms RicciFlow.Bamler.Structure.centredPolePStarLinearBound
