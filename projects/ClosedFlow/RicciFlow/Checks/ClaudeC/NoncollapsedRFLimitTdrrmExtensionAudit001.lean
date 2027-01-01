import RicciFlow.Bamler.Structure.NoncollapsedRFLimitTdrrmExtension

/-! Axiom audit of the extension child of `Lem_tdrrm` (Claude C). -/

open RicciFlow.Bamler.Structure

#print NoncollapsedRFLimitTdrrmExtensionStatement
#print NoncollapsedRFLimitTdrrmRadiusModulusStatement
#print NoncollapsedRFLimitTdrrmNeighbourhoodStatement
#check @noncollapsedRFLimitTdrrmExtension_of_children
#print axioms noncollapsedRFLimitTdrrmExtension_of_children
#check @tdrrmSmoothSet_subset_regularPart
#print axioms tdrrmSmoothSet_subset_regularPart
#check @exists_countable_dense_regularPart
#print axioms exists_countable_dense_regularPart
