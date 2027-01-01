/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredFlatCoreGramPoleProof

/-! # Axiom check for the FlatCore A2c Gram limit and A2d pole value assemblies -/

set_option autoImplicit false

#print axioms RicciFlow.Analysis.norm_gradient_eq_norm_iteratedFDeriv_one
#print axioms RicciFlow.Analysis.hasFDerivAt_inner_gradient_bound
#print axioms RicciFlow.Analysis.tendsto_inner_gradient_zero_of_lintegral
#print axioms RicciFlow.Bamler.Structure.centredPastSliceGram_of_children
#print axioms RicciFlow.Bamler.Structure.centredPastPoleValue_of_children
