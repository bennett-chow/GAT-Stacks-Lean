/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Calculus.SliceOfSpaceTimeL2
import RicciFlow.Bamler.Structure.RowSliceGenGlueRicciL2DecayProof

/-! # Axiom check for the slice `L²` lemma and the row Ricci `L²` decay child -/

set_option autoImplicit false

#print axioms RicciFlow.Analysis.ofReal_sq_le_two_mul_add
#print axioms RicciFlow.Analysis.ofReal_mul_slice_le
#print axioms RicciFlow.Analysis.tendsto_slice_lintegral_sq_of_spacetime
#print axioms RicciFlow.Bamler.Structure.ricciTensor_sq_le_normSq
#print axioms RicciFlow.Bamler.Structure.setLIntegral_le_inv_mul_withDensity
#print axioms RicciFlow.Bamler.Structure.setLIntegral_prod_le_iter
#print axioms RicciFlow.Bamler.Structure.setLIntegral_comp_le_chartAreaConst
#print axioms RicciFlow.Bamler.Structure.chartAreaConst_ne_top
#print axioms RicciFlow.Bamler.Structure.rowSliceGlueRicciL2Decay
