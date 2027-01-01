/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoSlicePreimagePointCaptureProof

/-! # Axiom check for the capture near one point, over the sequential continuity child -/

set_option autoImplicit false

#print axioms RicciFlow.Bamler.Structure.codimTwoSlicePreimagePointCapture_of_seqContinuity
#print axioms RicciFlow.Bamler.Structure.LimitRowSpacetimeMapsAlong'.exists_chart_ball
#print axioms Bamler.MetricFlow.exists_regularChart_interior
#print axioms Bamler.MetricFlow.RegularChart.exists_eq_of_mem_coordImage
#print axioms RicciFlow.Analysis.Manifold.ParamLocalInverse.contDiffAt_of_comp_eq_of_injOn
