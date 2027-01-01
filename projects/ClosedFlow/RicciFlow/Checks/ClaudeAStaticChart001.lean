/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoStaticChartChildrenProof

/-! Axiom audit of the static chart child of `CodimTwoAgeCompatChildrenProof.lean`
(Bamler III, `RF-30-arxiv-2.tex`, l.5826–5840), closed over worldline completeness. -/

set_option autoImplicit false

open RicciFlow.Bamler.Structure

#print axioms nontrivial_Iic_zero
#print axioms isBadRowSlabLimit_compat
#print axioms codimTwoRegularPointStaticChart_of_worldlineComplete
#print axioms isBadRowSlabLimit_ordConnected
#print axioms isBadRowSlabLimit_nontrivial
