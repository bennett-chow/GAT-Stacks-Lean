/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ChartBlowupRescaledJetBound
import RicciFlow.Bamler.Structure.ChartBlowupRescaledEquation
import RicciFlow.Bamler.Structure.ChartKernelGaussianUniverseProof
import RicciFlow.Bamler.Structure.SmallBallGaussianVolume

/-! # Assembly of the chart blow-up control and the Gaussian kernel asymptotics

Bamler III, arXiv:2009.03243v2, proof of `Thm_NN_in_limit` (c), step A1. The proved children
`chartBlowupRescaledJetBound` (J) and `chartBlowupRescaledEquation` (E) give the rescaled
control, the pointwise Gaussian limit, the local Nash bound and the Gaussian asymptotics.
-/

set_option autoImplicit false

universe u

namespace RicciFlow.Bamler.Structure

/-- The rescaled control of the chart blow-ups. -/
theorem chartBlowupRescaledControl : ChartBlowupRescaledControlStatement.{u} :=
  chartBlowupRescaledControl_of_jetBound_equation chartBlowupRescaledJetBound
    chartBlowupRescaledEquation

/-- The pointwise Gaussian limit of the chart kernel, universe-polymorphic. -/
theorem chartKernelPointwiseGaussianU : ChartKernelPointwiseGaussianStatementU.{u} :=
  chartKernelPointwiseGaussianU_of_jetBound_equation chartBlowupRescaledJetBound
    chartBlowupRescaledEquation

/-- The local Nash bound for the chart kernel, universe-polymorphic. -/
theorem chartKernelNashLocalU : ChartKernelNashLocalStatementU.{u} :=
  chartKernelNashLocalU_of_children chartKernelPointwiseGaussianU smallBallGaussianVolumeU

/-- The Gaussian asymptotics of the chart kernel, universe-polymorphic. -/
theorem chartKernelGaussianAsymptoticsU : ChartKernelGaussianAsymptoticsStatementU.{u} :=
  chartKernelGaussianAsymptoticsU_of_children chartKernelPointwiseGaussianU
    smallBallGaussianVolumeU

/-- The Gaussian asymptotics of the chart kernel (`Type`). -/
theorem chartKernelGaussianAsymptotics : ChartKernelGaussianAsymptoticsStatement :=
  chartKernelGaussianAsymptoticsStatement_of_U chartKernelGaussianAsymptoticsU.{0}

end RicciFlow.Bamler.Structure
