/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevEvolvedLocalDistProof
import RicciFlow.Bamler.Structure.WeakBckwdsDevChartInverseProof
import RicciFlow.Bamler.Structure.WeakBckwdsDevFinalSliceHamiltonProof
import RicciFlow.Bamler.Structure.WeakBckwdsDevFinalSliceShiProof

/-! # The evolved charts (hB) over the Euclidean varying-target transfer child

Bamler III, arXiv:2009.03243v2, proof of `Lem_weak_bckwds_pseudo`, lines 7293–7296. The
final-slice convergence (B2) is closed with no hypotheses from `weakBckwdsDevFinalSliceShi` and
`weakBckwdsDevFinalSliceHamilton`. `weakBckwdsDevEvolvedCharts_of_varyingTarget` states
`WeakBckwdsDevEvolvedChartsStatement` over `WeakBckwdsDevVaryingTargetTransferStatement` alone;
it is conditional on that child. -/

set_option autoImplicit false

universe u uE

namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **(B2) the final-slice convergence**, proved with no hypotheses. -/
theorem weakBckwdsDevFinalSliceConverges : WeakBckwdsDevFinalSliceConvergesStatement.{u} E :=
  weakBckwdsDevFinalSliceConverges_of_shi_hamilton weakBckwdsDevFinalSliceShi
    weakBckwdsDevFinalSliceHamilton

/-- **The evolved charts (hB) over the Euclidean varying-target transfer child.** -/
theorem weakBckwdsDevEvolvedCharts_of_varyingTarget
    (hT : WeakBckwdsDevVaryingTargetTransferStatement) :
    WeakBckwdsDevEvolvedChartsStatement.{u} E :=
  weakBckwdsDevEvolvedCharts_of_finalSlice_transfer weakBckwdsDevFinalSliceConverges
    (weakBckwdsDevChartTransfer_of_varyingTarget hT)

end RicciFlow.Bamler.Structure
