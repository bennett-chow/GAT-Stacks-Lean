/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RicciFlowHeatTranslationDefectBoundProof
import RicciFlow.Bamler.Structure.RicciFlowHeatTranslationDefectVolumeProof

/-! # The time-translation defect over the single remaining child

Bamler III, arXiv:2009.03243v2, proof of Theorem 15.60, TeX lines 5487–5496. With the evolution,
Laplacian-defect and volume-rate children proved (`ricciFlowLaplacianEvolution`,
`ricciFlowHeatLaplacianDefectBound`, `ricciFlowHeatVolumeRatePair`), the frozen generic leaf
`RicciFlowHeatTranslationDefectStatement` rests only on the generic heat-kernel child
`HeatTranslationDerivativeStatement` (the integrated `σ`-derivative of `Q`).
-/

set_option autoImplicit false
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **`RicciFlowHeatTranslationDefectStatement` from the integrated translation derivative.** -/
theorem ricciFlowHeatTranslationDefect_of_derivative
    (hA : HeatTranslationDerivativeStatement.{u} E) :
    RicciFlowHeatTranslationDefectStatement.{u} E :=
  ricciFlowHeatTranslationDefect_of_children hA ricciFlowHeatLaplacianDefectBound
    ricciFlowHeatVolumeRatePair

end RicciFlow.Bamler.Structure
