import RicciFlow.Bamler.Structure.NoncollapsedRFLimitShiftTransfer

/-! Axiom audit of the shifted-limit transfer `NoncollapsedRFLimitShiftTransferStatement` over
its child `NoncollapsedRFLimitShiftLimitStatement` (Claude C). -/

open RicciFlow.Bamler.Structure

#print NoncollapsedRFLimitShiftLimitStatement
#check @noncollapsedRFLimitShiftTransfer_of_child
#print axioms noncollapsedRFLimitShiftTransfer_of_child
#check @SmoothSeq.shiftRows
#print axioms SmoothSeq.shiftRows
#check @SmoothSeq.ShiftRow.metric_apply
#print axioms SmoothSeq.ShiftRow.metric_apply
#check @SmoothSeq.ShiftRow.mem_limitTimes_iff
#print axioms SmoothSeq.ShiftRow.mem_limitTimes_iff
#check @SmoothSeq.ShiftRow.variance_tendsto
#print axioms SmoothSeq.ShiftRow.variance_tendsto
#check @SmoothSeq.shiftRows_rowNash
#print axioms SmoothSeq.shiftRows_rowNash
#check @SmoothSeq.shiftRows_radius
#print axioms SmoothSeq.shiftRows_radius
#check @parabolicBoundRadius_shift
#print axioms parabolicBoundRadius_shift
#check @NoncollapsedRFLimit.eventually_interior_nashFloor
#print axioms NoncollapsedRFLimit.eventually_interior_nashFloor
