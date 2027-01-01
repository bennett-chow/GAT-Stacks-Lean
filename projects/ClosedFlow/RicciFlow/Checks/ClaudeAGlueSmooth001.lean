/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoSliceGlueIdentifySmoothProof

/-! Axiom audit (Claude A): the slice-glue identification transferring limits of smooth row
functions, its window case, and the consumers over the reparametrization children. -/

set_option autoImplicit false

#print axioms RicciFlow.Bamler.Structure.codimTwoSliceGlueIdentifyWindow_of_children''
#print axioms RicciFlow.Bamler.Structure.codimTwoSliceGlueIdentifyWindow_of_limitEmbed''
#print axioms RicciFlow.Bamler.Structure.codimTwoSliceGlueIdentify_of_children''
#print axioms RicciFlow.Bamler.Structure.codimTwoRegularSliceConeDataAtAgeCompat_of_children''
#print axioms RicciFlow.Bamler.Structure.codimTwoConeRadialChartsAtAgeCompatGen_of_glue_children''
#print axioms
  RicciFlow.Bamler.Structure.codimTwoRegularSliceConeDataAtAgeCompat_of_reparam_children''
#print axioms
  RicciFlow.Bamler.Structure.codimTwoConeRadialChartsAtAgeCompatGen_of_reparam_children''
