import RicciFlow.Bamler.Structure.NoncollapsedRFLimitTdrrmRadiusModulus

/-! Axiom audit of the radius modulus child of `Lem_tdrrm` (Bamler III, l.4836–4846; Claude C). -/

open RicciFlow.Bamler.Structure

#print NoncollapsedRFLimitTdrrmRadiusModulusStatement
#check @noncollapsedRFLimitTdrrmRadiusModulus
#print axioms noncollapsedRFLimitTdrrmRadiusModulus
#check @tdrrm_spatial_modulus
#print axioms tdrrm_spatial_modulus
#check @eventually_le_of_local_chain
#print axioms eventually_le_of_local_chain
#check @exists_worldline_of_transitionsTimeIndependent
#print axioms exists_worldline_of_transitionsTimeIndependent
#check @exists_local_eventually_edist_le_pair
