/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RowBridgeShiftRouteLimit
import RicciFlow.Bamler.Structure.RowBridgeShiftKernelChildren
import RicciFlow.Bamler.Structure.RowShiftContinuityChildren
import RicciFlow.Bamler.Structure.RowShiftKernelSameFlow
import RicciFlow.Bamler.Structure.SliceAmbientComparison
import RicciFlow.Bamler.Structure.RowShiftDistanceContinuityProof
import RicciFlow.Bamler.Structure.RowShiftKernelContinuityProved
import RicciFlow.Bamler.Structure.RowShiftMeasureContinuityProof
import RicciFlow.Bamler.Structure.RowBridgeLimitVariance

/-! # The row bridge along the shift route, proved

`noncollapsedRFLimitRowBridge` proves `NoncollapsedRFLimitRowBridgeStatement n` with no
hypotheses. It fills the two inputs of `noncollapsedRFLimitRowBridge_of_shiftRoute`:

* the one-row Lemma 19.1 child `RowBridgeShiftKernelStatement`, closed by
  `rowBridgeShiftKernel_of_children` over the same-flow child `rowShiftKernelSameFlow` and the
  shift continuity `rowShiftContinuity_of_children` (children B1–B4);
* the shared variance child `rowBridgeLimitVariance`.
-/

set_option autoImplicit false

namespace RicciFlow.Bamler.Structure

/-- **The shift continuity of the rows**, proved over its four children B1–B4. -/
theorem rowShiftContinuity : RowShiftContinuityStatement :=
  rowShiftContinuity_of_children sliceAmbientComparison rowShiftDistanceContinuity
    rowShiftKernelContinuity rowShiftMeasureContinuity

/-- **The one-row Lemma 19.1 child**, proved. -/
theorem rowBridgeShiftKernel : RowBridgeShiftKernelStatement :=
  rowBridgeShiftKernel_of_children rowShiftKernelSameFlow rowShiftContinuity

/-- **The row bridge along the row points of Lemma 19.1**, proved. -/
theorem noncollapsedRFLimitRowBridge (n : ℕ) [NeZero n] :
    NoncollapsedRFLimitRowBridgeStatement n :=
  noncollapsedRFLimitRowBridge_of_shiftRoute rowBridgeShiftKernel (rowBridgeLimitVariance n)

end RicciFlow.Bamler.Structure
