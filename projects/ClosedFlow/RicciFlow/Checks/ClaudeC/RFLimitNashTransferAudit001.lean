import RicciFlow.Bamler.Structure.RFLimitNashTransfer

/-! Axiom audit of the §2.3 Nash-entropy transfer (`RFLimitNashTransferStatement`) over
Theorem 15.45(a) and the small-scale child (Claude C). -/

open RicciFlow.Bamler.Structure

#print RFLimitNashTransferStatement
#print LimitNashSmallScaleRegularStatement
#print Box210RowNashStatement
#print Box210IntrinsicConvergenceStatement
#print Box210NullEveryStatement
#check @rfLimitNashTransfer_of_children
#print axioms rfLimitNashTransfer_of_children
#check @bamStruct_thm_2_5_of_box210Children
#print axioms bamStruct_thm_2_5_of_box210Children
