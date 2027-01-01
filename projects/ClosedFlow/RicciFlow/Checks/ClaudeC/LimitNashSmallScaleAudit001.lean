import RicciFlow.Bamler.Structure.LimitNashSmallScale

/-! Axiom audit of the small-scale Nash entropy at a regular limit point over its two
intrinsic children (Claude C). -/

open RicciFlow.Bamler.Structure

#print LimitNashSmallScaleRegularStatement
#print LimitNashKernelFloorStatement
#print LimitNashLocalGaussianStatement
#check @limitNashSmallScaleRegular_of_children
#print axioms limitNashSmallScaleRegular_of_children
#print axioms limitPointedNash_eq_setIntegral
