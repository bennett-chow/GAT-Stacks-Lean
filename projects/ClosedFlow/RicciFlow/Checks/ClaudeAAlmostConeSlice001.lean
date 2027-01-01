/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoAlmostConeSlice

/-! # Axiom audit for `CodimTwoAlmostConeSlice.lean` -/

set_option autoImplicit false

open RicciFlow.Bamler.Structure

#print axioms radial_toLimitRow
#print axioms SliceConvergence.CoordinateLimit.comp
#print axioms SliceConvergence.FunctionLimit.eventually_abs_sub_le
#print axioms sliceDefect_eq_zero_of_chart_small
#print axioms hess_identity_of_sliceRadialHessDefect_eq_zero
#print axioms LimitRow.radial_contMDiff
#print axioms SliceConvergence.FunctionLimit.exists_nhds_abs_sub_le
#print axioms sliceChart_gradSq_converges
#print axioms almostConeSliceEnergyDefectChart
#print axioms codimTwoAlmostConeSlice_of_children
#print axioms codimTwoAlmostConeSlice_of_open_children
