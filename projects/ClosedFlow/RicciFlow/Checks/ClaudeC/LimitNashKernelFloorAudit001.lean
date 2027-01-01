import RicciFlow.Bamler.Structure.LimitNashKernelFloor

/-! Axiom audit of the small-scale floor and integrability of the Nash potential at a regular
limit point over its `ℛ*` children (Claude C). -/

open RicciFlow.Bamler.Structure

#print LimitNashKernelFloorStatement
#print LimitNashStarFloorStatement
#print LimitNashStarExpMomentStatement
#print Box210SettingStatement
#print Box210NullEveryStatement
#check @limitNashKernelFloor_of_children
#print axioms limitNashKernelFloor_of_children
#print axioms abs_le_abs_add_two_mul_exp_half
