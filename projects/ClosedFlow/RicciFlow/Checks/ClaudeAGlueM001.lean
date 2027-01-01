/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowGlueMovingPointProof
import RicciFlow.Bamler.Structure.LimitRowGlueCaptureProof

/-! Axiom audit (Claude A): (G′-mv) `limitRowGlueMovingPoint` and (G′-conv)
`limitRowGlueCapture_of_chartCapture` (over the child `LimitRowGlueChartCaptureStatement`),
Bamler II arXiv:2008.09298v2 Theorem 9.31(c). -/

set_option autoImplicit false

#check @RicciFlow.Bamler.Structure.limitRowGlueMovingPoint
#print axioms RicciFlow.Bamler.Structure.limitRowGlueMovingPoint
#check @RicciFlow.Bamler.Structure.limitRowGlueCapture_of_chartCapture
#print axioms RicciFlow.Bamler.Structure.limitRowGlueCapture_of_chartCapture
