/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Manifold.PulledBackMeasureTests
import RicciFlow.Bamler.Structure.RowSliceGenGluePotentialTestsProof

/-! # Axiom check for the slice test convergence child and its generic helpers -/

set_option autoImplicit false

#print axioms RicciFlow.Bamler.Structure.rowSliceGluePotentialTestsGen_of_children
#print axioms RicciFlow.Bamler.Structure.rowSliceGluePotentialTestsGen_of_metric_density
#print axioms RicciFlow.Analysis.Manifold.PulledBackTests.chartGramParamDensity
#print axioms RicciFlow.Analysis.Manifold.PulledBackTests.tendsto_integral_pullback_withDensity
#print axioms RicciFlow.Analysis.Manifold.PulledBackTests.tendsto_integral_of_local
