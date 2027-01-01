/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1560RowTranslationAsymptoticChildren

/-! Statement check and axiom audit (Claude A): the children of
`Thm1560RowTranslationAsymptoticStatement` and their assemblies
(`Thm1560RowTranslationAsymptoticChildren.lean`). -/

set_option autoImplicit false

#check @RicciFlow.Bamler.Structure.thm1560RowChartPair
#check @RicciFlow.Bamler.Structure.thm1560RowFrozenPair
#check @RicciFlow.Bamler.Structure.RicciFlowHeatTranslationDefectStatement
#check @RicciFlow.Bamler.Structure.Thm1560RowDoubleWeakTransplantStatement
#check @RicciFlow.Bamler.Structure.Thm1560RowDoubleWeakTranslationStatement
#check @RicciFlow.Bamler.Structure.Thm1560RowPointwiseOfDoubleWeakStatement
#check @RicciFlow.Bamler.Structure.thm1560RowDoubleWeakTranslation_of_children
#check @RicciFlow.Bamler.Structure.thm1560RowTranslationAsymptotic_of_children
#check @RicciFlow.Bamler.Structure.thm1560RowTranslationAsymptotic_of_leaves

#print axioms RicciFlow.Bamler.Structure.thm1560RowDoubleWeakTranslation_of_children
#print axioms RicciFlow.Bamler.Structure.thm1560RowTranslationAsymptotic_of_children
#print axioms RicciFlow.Bamler.Structure.thm1560RowTranslationAsymptotic_of_leaves
