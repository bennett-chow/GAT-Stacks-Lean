/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1550RowSliceChartSplitJetProof
import RicciFlow.Bamler.Structure.Thm1550RowSliceChartRowGradientProof

/-! # Axiom check: Theorem 15.50 (iv), the gradient side of the row-slice chart children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.50, proof, TeX lines 5352–5383.
-/

set_option autoImplicit false

#print axioms RicciFlow.Bamler.Structure.thm1550RSJ_tendstoUniformlyOn_jet
#print axioms RicciFlow.Bamler.Structure.thm1550RSJ_eventually_splitting_contMDiff
#print axioms RicciFlow.Bamler.Structure.thm1550RowSliceChartSplitJet
#print axioms RicciFlow.Bamler.Structure.thm1550RRG_inner_eq_rsclGrad
#print axioms RicciFlow.Bamler.Structure.thm1550RRG_fderiv_comp_eq_inner
#print axioms RicciFlow.Bamler.Structure.thm1550RowSliceChartGradientIdentity
#print axioms RicciFlow.Bamler.Structure.thm1550RowSliceGradientChartLocal
#print axioms RicciFlow.Bamler.Structure.thm1550RowSliceGradientConvergence
