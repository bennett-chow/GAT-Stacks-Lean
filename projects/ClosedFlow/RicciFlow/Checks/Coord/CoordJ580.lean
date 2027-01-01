/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Manifold.RiemannianLocalLipGradProof

/-! # Axiom check J580: (lip-I) `RiemannianLocalLipOfGradBoundStatement`

`riemannianLocalLipOfGradBound` proves the frozen (lip-I) statement; the generic local bound
`abs_sub_le_mul_edist_of_gradFun_sq_le_on_ball` is its positive-dimensional core.
-/

set_option autoImplicit false
open RicciFlow.Analysis.Manifold

#print axioms abs_sub_le_mul_edist_of_gradFun_sq_le_on_ball
#print axioms riemannianLocalLipOfGradBound
