import RicciFlow.Analysis.Manifold.CenterOfMassParamConvGlue

/-! Axiom audit (Chat C): (G2) from its local finite child. -/

open RicciFlow.Analysis.Manifold

#print axioms exists_comRadius_bounds
#print axioms coordCenterEnergy_finset
#print axioms exists_local_package
#print axioms ballCentreChoice_eq
#print axioms mapCInfConvergenceOnCompacts_of_eventually_eqOn
#print axioms exists_local_agree
#print axioms paramCenterOfMassConvergence_of_local

/-- The closure of G2 over its single child, as a term. -/
example (h : ParamCenterOfMassConvLocalStatement) : ParamCenterOfMassConvergenceStatement :=
  paramCenterOfMassConvergence_of_local h
