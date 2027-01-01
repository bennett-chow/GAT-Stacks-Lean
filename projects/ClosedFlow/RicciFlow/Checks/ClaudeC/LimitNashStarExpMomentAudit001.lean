import RicciFlow.Bamler.Structure.LimitNashStarExpMoment

/-! Axiom audit of `limitNashStarExpMoment` (`LimitNashStarExpMomentStatement`, Bamler III,
`eq_fxpinfty_bounds`, second half) and its helpers (Claude C). -/

open RicciFlow.Bamler.Structure

#print LimitNashStarExpMomentStatement
#check @limitNashStarExpMoment
#print axioms limitNashStarExpMoment
#check @setLIntegral_exp_le_of_rows
#print axioms setLIntegral_exp_le_of_rows
#check @isOpen_smoothSlice
#print axioms isOpen_smoothSlice
