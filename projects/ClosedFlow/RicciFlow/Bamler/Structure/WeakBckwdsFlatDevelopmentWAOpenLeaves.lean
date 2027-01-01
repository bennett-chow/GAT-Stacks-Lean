/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1550AndChartsDevelopOpenBindings
import RicciFlow.Bamler.Structure.WeakBckwdsDevGlueProved
import RicciFlow.Bamler.Structure.WeakBckwdsDevEvolvedChartsOpen
import RicciFlow.Bamler.Structure.WeakBckwdsDevVaryingTargetJetBoundProofFinal

/-! # `hDevWA` over its open leaves

Bamler III, arXiv:2009.03243v2, `Lem_weak_bckwds_pseudo`. The flat-development child
`WeakBckwdsFlatDevelopmentWAStatement` is stated over its remaining open leaves: the three
no-expansion children, `Thm1560KernelIdentityStatement` (hK) and the four local leaves of the
forward slab (3A). The evolved-charts child (3B) is closed by
`weakBckwdsDevEvolvedCharts_of_varyingTarget weakBckwdsDevVaryingTargetTransfer`.

A joint import of this binding with the on-route `hprod` roots was checked clash-free
(Lane B audit, build log `batch-20261130T230457-B.log`). -/

set_option autoImplicit false

universe u uE

namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **`hDevWA` over its open leaves**, conditional on the three no-expansion children,
`Thm1560KernelIdentityStatement`, `WeakBckwdsDevRowRadialLocalSeqTimeStatement'`,
`WeakBckwdsDevRowRadialLocalSeqSpaceStatement'`,
`WeakBckwdsDevRowRadialKernelDefectSmallAtRegularStatement'` and
`WeakBckwdsDevRowSplitLapPairingSmallAtRegularStatement'`. -/
theorem weakBckwdsFlatDevelopmentWA_of_openLeaves
    (ha : WeakBckwdsDevNoExpansionCurvStatement.{u} E)
    (hb : WeakBckwdsDevNoExpansionCaptureStatement.{u} E)
    (hd : WeakBckwdsDevNoExpansionFarLimitStatement.{u} E)
    (hK : Thm1560KernelIdentityStatement.{u} E)
    (hT : WeakBckwdsDevRowRadialLocalSeqTimeStatement'.{u} E)
    (hX : WeakBckwdsDevRowRadialLocalSeqSpaceStatement'.{u} E)
    (hKD : WeakBckwdsDevRowRadialKernelDefectSmallAtRegularStatement'.{u} E)
    (hSL : WeakBckwdsDevRowSplitLapPairingSmallAtRegularStatement'.{u} E) :
    WeakBckwdsFlatDevelopmentWAStatement.{u} E :=
  weakBckwdsFlatDevelopmentWA_of_open' ha hb hd
    (weakBckwdsDevChartsDevelop_of_openLeaves hK hT hX hKD hSL
      (weakBckwdsDevEvolvedCharts_of_varyingTarget weakBckwdsDevVaryingTargetTransfer))

end RicciFlow.Bamler.Structure
