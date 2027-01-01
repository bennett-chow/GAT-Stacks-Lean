/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RowSliceGenGluePotentialChartProof

/-! Axiom audit of the regular-chart slice potential child over its time-variation and
slice-density children (`RowSliceGenGluePotentialChartProof.lean`). -/

set_option autoImplicit false

open RicciFlow.Bamler.Structure RicciFlow.Analysis.Calculus.Compactness

#print axioms mapCPConvergenceOn_const_seq_real
#print axioms mapCInfConvergenceOnCompacts_neg_log_sub_const
#print axioms rowSliceGluePotentialRegularChartGen_of_children
