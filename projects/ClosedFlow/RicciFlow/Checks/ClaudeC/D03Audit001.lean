import RicciFlow.Bamler.Structure.SingularSpace

/-! Axiom audit of D03, singular spaces (Bamler III, Definition 2.15) (Claude C). -/

open RicciFlow.Bamler.Structure

#check @IsLocalRiemannianIsometry
#check @IsRegularPoint
#check @SingularSpaceStructure
#check @IsSingularSpace
#print axioms SingularSpaceStructure.isRegularPoint
#print axioms riemannianEDistOf_euclideanMetric
#print axioms euclidean_volume_bounds
#print axioms singularSpaceStructure_self
#print axioms isSingularSpace_self
