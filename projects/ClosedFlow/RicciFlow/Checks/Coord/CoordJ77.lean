/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredPastSliceHessianDecayGenProof

/-! # Axiom check J77: child A2b `centredPastSliceHessianDecayGen`

`CentredPastSliceHessianDecayGenProof.lean`: the space-time chart Hessian `L²` decay in
dimension `n` and the uniform Hessian decay at the past slice.
-/

set_option autoImplicit false

#print axioms RicciFlow.Analysis.abs_norm_lt_of_mem_ball_prodGen
#print axioms RicciFlow.Analysis.eventually_spatialHessian_leGen
#print axioms RicciFlow.Bamler.Structure.eventually_chart_ellipticGen
#print axioms RicciFlow.Bamler.Structure.row_conjugate_estimatesGen
#print axioms RicciFlow.Bamler.Structure.centredSplittingChartHessianL2DecayGen
#print axioms RicciFlow.Bamler.Structure.pastWindow_subset_smoothGen
#print axioms RicciFlow.Bamler.Structure.pastWindow_subset_boundGen
#print axioms RicciFlow.Bamler.Structure.pastWindow_subset_childGen
#print axioms RicciFlow.Bamler.Structure.pastSlice_ball_subsetGen
#print axioms RicciFlow.Bamler.Structure.pastChartCoordGen_eq_forward
#print axioms RicciFlow.Bamler.Structure.centredPastSliceHessianDecayGen_of_hessL2
#print axioms RicciFlow.Bamler.Structure.centredPastSliceHessianDecayGen
