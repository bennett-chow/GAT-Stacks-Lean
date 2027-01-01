/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredPastFlatChartsGenSplit

/-! # Axiom check J47: child A of the flat core in dimension `n`, split

`centredPastFlatChartsGen_of_children` closes `CentredPastFlatChartsStatementGen E n` over five
named dimension-`n` children (`CentredPastFlatChartsGenSplit.lean`); the intermediate
assemblies and the shrinking lemma are proved.
-/

set_option autoImplicit false

#print axioms RicciFlow.Bamler.Structure.CentredChartsRegularGen.subseq
#print axioms RicciFlow.Bamler.Structure.FlatWindowConvergesGen.subseq
#print axioms RicciFlow.Bamler.Structure.CentredDevelopingChartsGen.exists_centredChartsRegularGen
#print axioms RicciFlow.Bamler.Structure.centredPastFlatDevelopingChartsGen_of_children
#print axioms RicciFlow.Bamler.Structure.centredPastFlatLimitChartsGen_of_children
#print axioms RicciFlow.Bamler.Structure.centredPastFlatChartsGen_of_limitCharts
#print axioms RicciFlow.Bamler.Structure.centredPastFlatChartsGen_of_children
