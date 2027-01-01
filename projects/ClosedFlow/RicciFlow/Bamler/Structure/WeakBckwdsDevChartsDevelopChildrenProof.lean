/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevChartsDevelopChildrenProofC
import RicciFlow.Bamler.Structure.WeakBckwdsDevChartsDevelopChildrenProofE2

/-! # Child (3) of the flat development over its remaining open inputs

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_weak_bckwds_pseudo`,
lines 7293–7296. `weakBckwdsDevChartsDevelop_of_children`
(`WeakBckwdsDevChartsDevelopChildren.lean`) closes `WeakBckwdsDevChartsDevelopStatement` over
(3A), (3B), (3E), (3C). Here (3C) is proved (`weakBckwdsDevSmoothSubseq`) and (3E) is reduced
to the higher-order Euclidean child (E2′) (`weakBckwdsDevPullbackDerivBound_of_higher`), so the
parent rests on (3A), (3B) and (E2′).
-/

set_option autoImplicit false
noncomputable section
universe u uE
namespace RicciFlow.Bamler.Structure
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **`WeakBckwdsDevChartsDevelopStatement` over (3A), (3B) and (E2′).** -/
theorem weakBckwdsDevChartsDevelop_of_open
    (hA : WeakBckwdsDevForwardSlabStatement.{u} E)
    (hB : WeakBckwdsDevEvolvedChartsStatement.{u} E)
    (hE2' : WeakBckwdsDevEuclidPullbackHigherDerivBoundStatement) :
    WeakBckwdsDevChartsDevelopStatement.{u} E :=
  weakBckwdsDevChartsDevelop_of_children hA hB (weakBckwdsDevPullbackDerivBound_of_higher hE2')
    weakBckwdsDevSmoothSubseq

end RicciFlow.Bamler.Structure
