/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoAgeCompatGuardedProof

/-! Axiom audit of the guarded age-`a` glue chain (`CodimTwoAgeCompatGuardedProof.lean`),
Bamler III `RF-30-arxiv-2.tex` lines 5742–5838 and 5915–5935. -/

set_option autoImplicit false

open RicciFlow.Bamler.Structure

#print axioms codimTwoConeRadialChartsAtAgeCompatGen_of_children'
#print axioms codimTwoConeRadialChartsAtAgeCompatGen_closed'
#print axioms codimTwoRegularSliceConeDataAtAgeCompat_of_window'
#print axioms codimTwoRegularSliceConeDataAtAgeCompat_of_reparam_children'
#print axioms codimTwoConeRadialChartsAtAgeCompatGen_of_reparam_children'
