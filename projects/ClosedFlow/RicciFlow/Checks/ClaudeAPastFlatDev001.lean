/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredPastFlatDevelopingChartsProof

/-! # Axiom check: the past flat developing charts over three children

`centredPastFlatDevelopingCharts_of_children` proves `CentredPastFlatDevelopingChartsStatement`
from `CentredPastCurvatureDecayStatement` (Bamler content, TeX 7101–7144),
`NearlyFlatExpChartsStatement` (normal coordinates of nearly flat slices) and
`PastWindowOfSliceStatement` (Hamilton's coordinate lemma on the past window).
-/

set_option autoImplicit false

#print axioms RicciFlow.Bamler.Structure.splittingStart_le_sub_one
#print axioms RicciFlow.Bamler.Structure.centredPastFlatDevelopingCharts_of_children
