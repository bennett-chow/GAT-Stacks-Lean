/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoConeRadialAtAgeProof

/-! Axiom audit (Claude A): the radial cone charts at one age over the slice cone limit. -/

set_option autoImplicit false

#print axioms RicciFlow.Bamler.Structure.exists_chart_patch
#print axioms RicciFlow.Bamler.Structure.contDiffOn_chart_comp
#print axioms RicciFlow.Bamler.Structure.SliceConvergence.mapCInf_comp
#print axioms RicciFlow.Bamler.Structure.rowSliceMetricCoord_smul_smul
#print axioms RicciFlow.Bamler.Structure.sliceMetricCoord_smul_smul
#print axioms RicciFlow.Bamler.Structure.rowSliceMetricCoord_contDiffOn
#print axioms RicciFlow.Bamler.Structure.mapCInfConvergenceOnCompacts_const_mul
#print axioms RicciFlow.Bamler.Structure.SliceConvergence.metric_comp
#print axioms RicciFlow.Bamler.Structure.CodimTwoBadRowGen.sub_mem_splittingBand
#print axioms RicciFlow.Bamler.Structure.eventually_coord_radial_contMDiff
#print axioms RicciFlow.Bamler.Structure.CodimTwoSliceConeLimitGen.isOpen_halfSpace
#print axioms RicciFlow.Bamler.Structure.CodimTwoSliceConeLimitGen.chart_local
#print axioms RicciFlow.Bamler.Structure.CodimTwoSliceConeLimitGen.toAgeCharts
#print axioms RicciFlow.Bamler.Structure.codimTwoConeRadialChartsAtAgeGen_of_sliceConeLimit
#print axioms RicciFlow.Bamler.Structure.codimTwoConeRadialChartsAtAgeGen_of_le_one
