/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RowSliceGoodPointsFloorRoute

/-! # Axiom check for the curvature-floor route to `RowSliceGoodPointsCloseStatementGen'`

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, Definitions 6.7 and 6.10; Bamler, HK paper
arXiv:2008.07093v3, `HK08-arxiv-3.tex`, `Cor_P_sub_Pvar`(b), l.1916–1925.
-/

set_option autoImplicit false

#print axioms Bamler.MetricFlow.Correspondence.ConjugateFlowConvergesWithin.eventually_exceptional
#print axioms Bamler.MetricFlow.exists_mem_Icc_not_mem_of_volume_lt
#print axioms Bamler.MetricFlow.wassersteinOnePrimal_le_of_map_le
#print axioms Bamler.MetricFlow.wassersteinOnePrimal_kernelProbability_mono
#print axioms Bamler.MetricFlow.ConjugateHeatFlow.wassersteinOnePrimal_kernel_val_le
#print axioms RicciFlow.Bamler.Structure.floorRoute_sqrt_ricci_le
#print axioms RicciFlow.Bamler.Structure.floorRoute_distanceAtOn_congr_source
#print axioms RicciFlow.Bamler.Structure.kernelSlab_edist_lt_of_floor
#print axioms RicciFlow.Bamler.Structure.SplitStaticRows.kernelStart_le_neg_four
#print axioms RicciFlow.Bamler.Structure.rowSliceGoodPointsCloseStatementGen'_floorRoute
