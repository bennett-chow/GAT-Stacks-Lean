/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RicciFlowHeatTranslationDerivativeProof

/-! Statement check and axiom audit (Claude A): the integrated translation derivative
`HeatTranslationDerivativeStatement` (Bamler III, arXiv:2009.03243v2, TeX 5487–5496) over its
three generic children (`RicciFlowHeatTranslationDerivativeChildren.lean`). -/

set_option autoImplicit false

#check @RicciFlow.Bamler.Structure.HeatTranslationDerivativeStatement
#check @RicciFlow.Bamler.Structure.HeatTranslationPairHasDerivStatement
#check @RicciFlow.Bamler.Structure.HeatTranslationPairStartContinuityStatement
#check @RicciFlow.Bamler.Structure.HeatTranslationPairDerivContinuityStatement

#print axioms RicciFlow.Bamler.Structure.heatTranslationDerivative_of_children
#print axioms RicciFlow.Bamler.Structure.ricciFlowHeatTranslationDefect_of_translationChildren
#print axioms RicciFlow.Bamler.Structure.heatTranslationPairHasDeriv
#print axioms RicciFlow.Bamler.Structure.HeatTranslationDerivativeProof.pair_hasDerivAt
#print axioms RicciFlow.Bamler.Structure.HeatTranslationDerivativeProof.diag_lip
#print axioms RicciFlow.Bamler.Structure.HeatTranslationDerivativeProof.diag_hasDerivAt
#print axioms RicciFlow.Bamler.Structure.HeatTranslationDerivativeProof.start_hasDerivAt
#print axioms RicciFlow.Bamler.Structure.HeatTranslationDerivativeProof.compose
#print axioms RicciFlow.Bamler.Structure.HeatTranslationDerivativeProof.ke_unfold
#print axioms RicciFlow.Bamler.Structure.HeatTranslationDerivativeProof.ke_abs_le
#print axioms RicciFlow.Bamler.Structure.HeatTranslationDerivativeProof.ke_continuous
#print axioms RicciFlow.Bamler.Structure.HeatTranslationDerivativeProof.lap_bound
#print axioms RicciFlow.Bamler.Structure.HeatTranslationDerivativeProof.lap_continuous
#print axioms RicciFlow.Bamler.Structure.HeatTranslationDerivativeProof.lap_continuousOn
#print axioms RicciFlow.Bamler.Structure.HeatTranslationDerivativeProof.prod_lip
#print axioms RicciFlow.Bamler.Structure.HeatTranslationDerivativeProof.td_lip
#print axioms RicciFlow.Bamler.Structure.HeatTranslationDerivativeProof.td_hasDerivAt
#print axioms RicciFlow.Bamler.Structure.HeatTranslationDerivativeProof.td_cont
#print axioms RicciFlow.Bamler.Structure.HeatTranslationDerivativeProof.abs_bound
