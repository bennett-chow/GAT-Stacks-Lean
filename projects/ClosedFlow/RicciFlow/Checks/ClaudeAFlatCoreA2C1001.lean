/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredFlatCoreA2C1Proof

/-! Axiom audit of the centred flat core children A2 (`CentredPastLinearCoordinatesStatement`)
and C1 (`CentredForwardCoordinateLimitStatement`), closed over named analytic children in
`CentredFlatCoreA2C1Proof.lean`, and of the generic helpers they use. -/

set_option autoImplicit false

open RicciFlow.Analysis.Calculus RicciFlow.Analysis.Heat.EuclideanJetLimits
open RicciFlow.Bamler.Structure

#print axioms centredPastLinearCoordinates_of_children
#print axioms centredForwardCoordinateLimit_of_children
#print axioms exists_subseq_linear_limit
#print axioms exists_subseq_heat_limit
#print axioms exists_exhaustion_smooth_limits
#print axioms iteratedFDeriv_prod_slice_eq
#print axioms norm_iteratedFDeriv_prod_slice_le
#print axioms fderiv_fderiv_prod_slice
#print axioms derivWithin_Icc_prod_slice
#print axioms eqOn_affine_of_iteratedFDerivWithin_two_eq_zero
#print axioms eq_zero_of_tendsto_of_eventually_norm_le
#print axioms fderiv_eq_curry_iteratedFDeriv_one
#print axioms fderivWithin_eq_curry_iteratedFDerivWithin_one
