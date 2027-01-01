/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ChartKernelPointwiseGaussianCompactness
import RicciFlow.Bamler.Structure.ChartKernelPointwiseGaussianDistance

/-! # The pointwise Gaussian asymptotics over the blow-up compactness child

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Thm_NN_in_limit` (c),
l.5317–5325. The frozen `ChartKernelPointwiseGaussianStatement` and its universe-polymorphic
sibling `ChartKernelPointwiseGaussianStatementU` rest on one open child,
`ChartBlowupCompactnessStatement` (step A1: subconvergence of the rescaled densities in the
blow-up chart to a concentrating Euclidean heat limit). Proved along the way:

* A2, the Widder identification of such a limit with the Gaussian
  (`RicciFlow.Analysis.Heat.ChartBlowup.IsConcentratingHeatLimit.eq_heatKernel`);
* the geometry of the blow-up chart (`chartBlowupDistance`);
* A3, the logarithmic bound from uniform convergence (`chartKernelPointwiseGaussian_of_rescaled`).
-/

set_option autoImplicit false

universe u

namespace RicciFlow.Bamler.Structure

/-- **Headline (universe-polymorphic).** -/
theorem chartKernelPointwiseGaussianU_of_children
    (hC : ChartBlowupCompactnessStatement.{u}) :
    ChartKernelPointwiseGaussianStatementU.{u} :=
  chartKernelPointwiseGaussianU_of_compactness chartBlowupDistance hC

/-- **Headline: the frozen `ChartKernelPointwiseGaussianStatement` over the compactness
child.** -/
theorem chartKernelPointwiseGaussian_of_children
    (hC : ChartBlowupCompactnessStatement.{0}) :
    ChartKernelPointwiseGaussianStatement :=
  chartKernelPointwiseGaussianStatement_of_U (chartKernelPointwiseGaussianU_of_children hC)

end RicciFlow.Bamler.Structure
