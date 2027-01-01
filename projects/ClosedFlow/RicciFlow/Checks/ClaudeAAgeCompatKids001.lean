/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoAgeCompatChildrenProof

/-! Axiom audit of the two age-compatibility children of
`CodimTwoRegularSliceConeDataAtAgeCompatProof.lean`, closed over smaller children. -/

set_option autoImplicit false

open RicciFlow.Bamler.Structure

#print axioms codimTwoRegularChartStaticExtend_of_static
#print axioms LimitRowSpacetimeMapsAlong'.redefineAt
#print axioms codimTwoSliceGlueIdentify_of_children
