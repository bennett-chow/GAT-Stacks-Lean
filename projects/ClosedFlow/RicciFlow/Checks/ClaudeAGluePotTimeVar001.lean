/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Calculus.SliceTimeShift
import RicciFlow.Bamler.Structure.RowSliceGenGluePotentialTimeVariationProof

/-! # Axiom check for the potential time-variation child over the kernel slice bounds -/

set_option autoImplicit false

#print axioms RicciFlow.Analysis.Calculus.iteratedFDeriv_slice_eq
#print axioms RicciFlow.Analysis.Calculus.norm_iteratedFDeriv_slice_sub_le
open RicciFlow.Bamler.Structure in
#print axioms rowSliceGluePotentialTimeVariationGen_of_kernelSliceBounds
