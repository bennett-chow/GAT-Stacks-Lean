/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.FlatWindowSliceCoefficientsProof

/-! Axiom audit (Claude A): `FlatWindowSliceCoefficientsStatement`
(`FlatWindowSliceCoefficientsProof.lean`), child 4 of `CentredPastFlatChartsInjOnChildren`. -/

set_option autoImplicit false

#check @RicciFlow.Bamler.Structure.flatWindowSliceCoefficients
#print axioms RicciFlow.Bamler.Structure.norm_iteratedFDeriv_slice_le_within
#print axioms RicciFlow.Bamler.Structure.rowFlatDefect_contDiffOn_closedWindow
#print axioms RicciFlow.Bamler.Structure.pullbackCoefficients_C2_of_window
#print axioms RicciFlow.Bamler.Structure.flatWindowSliceCoefficients
