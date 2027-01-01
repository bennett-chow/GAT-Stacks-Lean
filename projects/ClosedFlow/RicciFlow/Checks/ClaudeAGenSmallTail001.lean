/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RowSliceGenSmallTailProof

/-! # Axiom audit for the dimension-`n` small-`q` row tail -/

set_option autoImplicit false

open RicciFlow.Bamler.Structure

#print axioms rowSliceRadialTestSliceBoundGen'
#print axioms rowSliceRadialTestMeasurableGen'
#print axioms rowSliceSmallMassTimeRegularityGen'_of_pos
#print axioms rowSliceSmallMassTimeRegularityGen'_of_dimZero
#print axioms rowSliceDriftPointwiseGen'
#print axioms rowSlicePairingMomentAveragedGen'
#print axioms rowSliceGradientDefectAveragedGn
#print axioms rowSliceDriftDefectAveragedGn
#print axioms rowSliceRadialTestAveragedGn
#print axioms rowSliceSmallRadialTailGen'
