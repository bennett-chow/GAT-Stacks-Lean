/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1550RowSliceChartLaplacianZeroProof
import RicciFlow.Bamler.Structure.Thm1550RowSliceChartMetricC1Proof

/-! # Check: the chart Laplacian zero child and the `C¹` metric extraction

Axiom closure of `rsclChartLaplacianZero` and `thm1550RowSliceChartMetricC1` (Bamler III,
arXiv:2009.03243v2, Theorem 15.50) and of their helpers.
-/

set_option autoImplicit false

#print axioms RicciFlow.Bamler.Structure.rsclChartLaplacianZero
#print axioms RicciFlow.Bamler.Structure.rsclC1_tendstoUniformlyOn
#print axioms RicciFlow.Bamler.Structure.rsclC1_coord_contDiffOn
#print axioms RicciFlow.Bamler.Structure.rsclC1_exists_slice_read_smooth
#print axioms RicciFlow.Bamler.Structure.thm1550RowSliceChartMetricC1
