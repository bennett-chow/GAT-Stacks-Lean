/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RicciFlowHeatTranslationDefectChildren
import RicciFlow.Bamler.Structure.RicciFlowHeatTranslationDefectReductionProof

/-! Statement check and axiom audit (Claude A): the children of
`RicciFlowHeatTranslationDefectStatement` (Bamler III, arXiv:2009.03243v2, TeX 5487–5496) and
their assembly (`RicciFlowHeatTranslationDefectChildren.lean`). -/

set_option autoImplicit false

#check @RicciFlow.Bamler.Structure.RicciFlowHeatTranslationDefectStatement
#check @RicciFlow.Bamler.Structure.HeatTranslationDerivativeStatement
#check @RicciFlow.Bamler.Structure.RicciFlowLaplacianEvolutionStatement
#check @RicciFlow.Bamler.Structure.RicciFlowHeatLaplacianDefectBoundStatement
#check @RicciFlow.Bamler.Structure.RicciFlowHeatVolumeRatePairStatement
#check @RicciFlow.Bamler.Structure.ricciFlowHeatTranslationDefect_of_children

#print axioms RicciFlow.Bamler.Structure.rfhtd_abs_le_half
#print axioms RicciFlow.Bamler.Structure.rfhtd_lintegral_translate_le
#print axioms RicciFlow.Bamler.Structure.ricciFlowHeatTranslationDefect_of_children
#print axioms RicciFlow.Bamler.Structure.ricciFlowLaplacianEvolution
#print axioms RicciFlow.Bamler.Structure.rfhtd_abs_two_inner_le
#print axioms RicciFlow.Bamler.Structure.ricciFlowHeatLaplacianDefectBound_of_evolution
#print axioms RicciFlow.Bamler.Structure.ricciFlowHeatLaplacianDefectBound
#print axioms RicciFlow.Bamler.Structure.ricciFlowHeatVolumeRatePair
#print axioms RicciFlow.Bamler.Structure.ricciFlowHeatTranslationDefect_of_derivative
#print axioms RicciFlow.Bamler.Structure.rfhtd_laplacianDefect_contMDiffOn
#print axioms RicciFlow.Bamler.Structure.rfhtd_laplacianDefect_box
