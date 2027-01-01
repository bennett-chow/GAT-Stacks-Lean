import RicciFlow.Bamler.Structure.ConeLimitRadialIdentities

/-! # Axiom audit 001 for the radial identities closure

Audits `RicciFlow.Bamler.Structure.radialIdentities_of_children` (the closure of
`RadialIdentitiesStatement` over three open child statements) and every proved
child and helper in `ConeLimitRadialIdentities.lean`.
-/

open RicciFlow.Bamler.Structure

#print axioms radialIdentities_of_children
#print axioms radialIdentities_of_pointwise
#print axioms coordinateUnitGradient
#print axioms radialEnergyLimit_of_tests
#print axioms radialPairingLimit_of_tests
#print axioms SplitStaticLimit.eq_zero_of_gaussian_tests
#print axioms SplitStaticLimit.normGradSqFun_coordinate
#print axioms SplitStaticLimit.normGradSqFun_add_const_mul
#print axioms SplitStaticLimit.radialPotential_contMDiff
