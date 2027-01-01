/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevFinalWindowSliceChartProof

/-! Axiom audit (Claude A): child IG1a `WeakBckwdsDevFinalWindowSliceChartStatement`, proved
(Bamler III arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_weak_bckwds_pseudo`,
line 7294). -/

set_option autoImplicit false

#print axioms RicciFlow.Bamler.Structure.weakBckwdsDevSliceChart_bilin_smul_le
#print axioms RicciFlow.Bamler.Structure.SplitStaticLimitGen.exists_nhds_sliceControlledChart
#print axioms RicciFlow.Bamler.Structure.weakBckwdsDevFinalWindowSliceChart
#print axioms RicciFlow.Bamler.Structure.weakBckwdsDevFinalWindowControlledChart_of_drift
