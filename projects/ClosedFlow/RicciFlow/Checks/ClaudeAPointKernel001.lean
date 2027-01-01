/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RowSlicePointKernelConvergenceProof

/-! Axiom check for `RowSlicePointKernelLimitStatementGen'` over its two children. -/

open RicciFlow.Bamler.Structure

#print axioms limitPointRegularFloor_of_le
#print axioms ClosedUnitRicciSource.kernelSlabPair_spaceTime_ext
#print axioms rowSlicePointKernelLimitGen'_of_children
#print axioms Bamler.MetricFlow.Correspondence.probability_eq_of_wassersteinOnePrimal_limits
#print axioms
  Bamler.MetricFlow.Correspondence.ConjugateFlowConvergesWithinOnCompacts.eq_none_of_eq_some
#print axioms kernelConvergenceGen'_holds
#print axioms rowSlicePointKernelLimitGen'_of_limitPointRegular
