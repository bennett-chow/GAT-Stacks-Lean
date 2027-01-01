import RicciFlow.Bamler.Structure.BoxThm25

/-! Axiom audit of ConeALE box #6 (`bamStruct_thm_2_5`) and the §2.3 `Setting` adapter
(Claude C). -/

open RicciFlow.Bamler.Structure

#print BamStructBoxes.bamStruct_thm_2_5_Statement
#print NoncollapsedRFLimitRadiusTransferStatement
#print NoncollapsedRFLimitNashFloorStatement
#print RFLimitNashTransferStatement
#check @bamStruct_thm_2_5_of_children
#print axioms bamStruct_thm_2_5_of_children
#check @bamStruct_thm_2_5_of_nashTransfer
#print axioms bamStruct_thm_2_5_of_nashTransfer
#check @noncollapsedRFLimitRadiusTransfer_of_nashTransfer
#print axioms noncollapsedRFLimitRadiusTransfer_of_nashTransfer
#check @noncollapsedRFLimitNashFloor_of_nashTransfer
#print axioms noncollapsedRFLimitNashFloor_of_nashTransfer
#check @NoncollapsedRFLimit.exists_rowRegularChart
#print axioms NoncollapsedRFLimit.exists_rowRegularChart
#check @NoncollapsedRFLimit.toSetting
#print axioms NoncollapsedRFLimit.toSetting
#check @NoncollapsedRFLimit.toSetting'
#print axioms NoncollapsedRFLimit.toSetting'
#check @box210Setting
#print axioms box210Setting
#check @NoncollapsedRFLimit.pairs_regularPartsCompatible
#print axioms NoncollapsedRFLimit.pairs_regularPartsCompatible
#check @NoncollapsedRFLimit.row_isIntrinsic
#print axioms NoncollapsedRFLimit.row_isIntrinsic
#check @NoncollapsedRFLimit.pairs_isHConcentrated
#print axioms NoncollapsedRFLimit.pairs_isHConcentrated
#check @NoncollapsedRFLimit.nash_eq
#print axioms NoncollapsedRFLimit.nash_eq
#check @NoncollapsedRFLimit.nash_eq'
#print axioms NoncollapsedRFLimit.nash_eq'
