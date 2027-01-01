/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.FlatKillingFieldGrowthChainProof
import RicciFlow.Bamler.Structure.FlatKillingFieldGrowthMetricProof
import RicciFlow.Bamler.Structure.FlatKillingFieldGrowthTransitionProof
import RicciFlow.Bamler.Structure.FlatKillingFieldGrowthAffineProof
import RicciFlow.Bamler.Structure.FlatKillingFieldGrowthProof

/-! Axiom audit (Claude A): (β1a-2-i) `FlatKillingFieldGrowthStatement` over its children
(Bamler III arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, line 7138). -/

set_option autoImplicit false

#print axioms RicciFlow.Bamler.Structure.flatKillingFieldGrowth_of_children
#print axioms RicciFlow.Bamler.Structure.FlatKillingFieldGrowthChainProof.chain_aux
#print axioms RicciFlow.Bamler.Structure.riemannianLocalLipschitzChain
#print axioms RicciFlow.Bamler.Structure.flatChartMetricNorm
#print axioms RicciFlow.Bamler.Structure.flatChartTransitionNorm_of_localMazurUlam
#print axioms RicciFlow.Bamler.Structure.FlatKillingFieldGrowthAffineProof.affine_of_locallyAffine
#print axioms RicciFlow.Bamler.Structure.FlatKillingFieldGrowthAffineProof.orbit_chart_hasDerivAt
#print axioms RicciFlow.Bamler.Structure.flatChartKillingAffine_of_localMazurUlam
#print axioms RicciFlow.Bamler.Structure.localMazurUlam
#print axioms RicciFlow.Bamler.Structure.flatKillingFieldGrowth_of_routeChildren
#print axioms RicciFlow.Bamler.Structure.flatKillingActionGrowth_of_routeChildren
#print axioms RicciFlow.Bamler.Structure.flatKillingFieldGrowth_of_flatChartDistance
#print axioms RicciFlow.Bamler.Structure.flatKillingActionGrowth_of_flatChartDistance
