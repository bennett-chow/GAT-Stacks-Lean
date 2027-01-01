/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1550RowSliceChartCoordFormulaProof
import RicciFlow.Bamler.Structure.Thm1550RowSliceChartLocalChildren
import RicciFlow.Bamler.Structure.Thm1550RowSliceChartMetricC0Proof
import RicciFlow.Bamler.Structure.Thm1550RowSliceChartJetRegularProof
import RicciFlow.Bamler.Structure.Thm1550RowSliceChartGradientIdentityProof

/-! # Axiom check: Theorem 15.50 (iv) row-slice chart-local children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.50, proof, TeX lines 5352–5383.
-/

set_option autoImplicit false

#print axioms RicciFlow.Bamler.Structure.rscl_eventually_abs_sub_le
#print axioms RicciFlow.Bamler.Structure.rscl_eventually_abs_le_of_eq_zero
#print axioms RicciFlow.Bamler.Structure.rscl_continuousOn_grad
#print axioms RicciFlow.Bamler.Structure.rscl_continuousOn_lap
#print axioms RicciFlow.Bamler.Structure.rscl_exists_chart_nbhd
#print axioms RicciFlow.Bamler.Structure.thm1550RowSliceGradientChartLocal_of_children
#print axioms RicciFlow.Bamler.Structure.thm1550RowSliceLaplacianChartLocal_of_children
#print axioms RicciFlow.Bamler.Structure.thm1550RowSliceChartMetricC0
#print axioms RicciFlow.Bamler.Structure.rsclChartJetRegular
#print axioms RicciFlow.Bamler.Structure.rsclChartGradientIdentity
#print axioms RicciFlow.Bamler.Structure.thm1550RowSliceGradientChartLocal_of_rowChildren
#print axioms RicciFlow.Bamler.Structure.thm1550RowSliceLaplacianChartLocal_of_rowChildren
