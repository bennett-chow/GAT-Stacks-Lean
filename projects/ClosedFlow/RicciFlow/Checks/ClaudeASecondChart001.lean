/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitFromStrongSplittingSecondChart

/-! # Axiom check for the second-order slice-chart convergence

The chart theorems rest on the named coordinate-formula children
`SliceChartHessianFormulaStatement` and `SliceChartLaplacianFormulaStatement`, which enter
as hypotheses; the closures below must be the standard three axioms.
-/

set_option autoImplicit false

#print axioms RicciFlow.Bamler.Structure.sliceChart_jet_tendsto
#print axioms RicciFlow.Bamler.Structure.sliceHessianChartConvergence_of_formula
#print axioms RicciFlow.Bamler.Structure.sliceLaplacianChartConvergence_of_formula
#print axioms RicciFlow.Bamler.Structure.strongSplittingSliceHessian_of_rowSmall
#print axioms RicciFlow.Bamler.Structure.strongSplittingSliceTime_of_rowSmall
