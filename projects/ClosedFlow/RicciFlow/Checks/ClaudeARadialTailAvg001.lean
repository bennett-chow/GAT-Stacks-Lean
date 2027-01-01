/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RowSliceSmallRadialTailAveragedProof

/-! # Axiom audit for `RowSliceSmallRadialTailAveragedProof.lean` -/

set_option autoImplicit false

open RicciFlow.Bamler.Structure

#print axioms radialTest_integral_ge
#print axioms radialTest_markov
#print axioms rowSlice_isProbabilityMeasure
#print axioms rowSliceRadialTestLevelTwo'_of_children
#print axioms rowSliceSmallRadialTailLevelTwo_of_averaged
#print axioms rowSliceSmallRadialTailLevelTwo_of_averagedChildren
