import RicciFlow.Bamler.Structure.NoncollapsedRFLimitShiftCorrTransfer
/-! Axiom audit of the shifted-correspondence transfer and its closing results (Chat C). -/
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option pp.proofs true
open RicciFlow.Bamler.Structure
#check @shiftCorrTransfer
#print axioms shiftCorrTransfer
#print axioms ShiftCorr.pointConvergesWithin_parabolicRescale
#print axioms ShiftCorr.pointConvergesWithin_truncate
#check @noncollapsedRFLimitShiftCorrespondence
#print axioms noncollapsedRFLimitShiftCorrespondence
#check @noncollapsedRFLimitShiftLimit
#print axioms noncollapsedRFLimitShiftLimit
example : ShiftCorrTransferStatement := shiftCorrTransfer
example : NoncollapsedRFLimitShiftCorrespondenceStatement :=
  noncollapsedRFLimitShiftCorrespondence_of_transfer shiftCorrTransfer
example : NoncollapsedRFLimitShiftLimitStatement :=
  noncollapsedRFLimitShiftLimit_of_transfer shiftCorrTransfer
