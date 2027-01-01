/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Calculus.SliceTimeVariation
import RicciFlow.Bamler.Structure.RowSliceGenGlueMetricTimeVariationProof

/-! # Axiom check for the time-variation child over the Ricci decay child -/

set_option autoImplicit false

#print axioms RicciFlow.Analysis.Calculus.norm_iteratedFDeriv_sub_slice_le
#print axioms RicciFlow.Analysis.Calculus.MapCPConvergenceOn.sub_slice_of_hasDerivAt
open RicciFlow.Bamler.Structure in
#print axioms rowSliceGlueMetricTimeVariationGen_of_ricciDecay
open RicciFlow.Bamler.Structure in
#print axioms ClosedUnitRicciSource.hasDerivAt_rowMetricCoord
open RicciFlow.Bamler.Structure in
#print axioms LimitRowSpacetimeMapsAlong'.contDiffAt_rowMetricCoord_of_mem
