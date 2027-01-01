/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RowShiftKernelContinuityChildren
import RicciFlow.Bamler.Structure.RowDiagonalConcentrationProof
import RicciFlow.Bamler.Structure.RowShiftDistanceContinuityProof
import RicciFlow.Bamler.Structure.KernelMapMixture

/-! # Child (B3) of the row-shift continuity, proved

`rowShiftKernelContinuity` proves `RowShiftKernelContinuityStatement` with no hypotheses, filling
the three inputs of `rowShiftKernelContinuity_of_children`: the diagonal concentration (D), the
kernel-map mixture (M) and the distance continuity (B2).
-/

set_option autoImplicit false

namespace RicciFlow.Bamler.Structure

/-- **Child (B3): continuity of the shifted kernels**, proved. -/
theorem rowShiftKernelContinuity : RowShiftKernelContinuityStatement :=
  rowShiftKernelContinuity_of_children rowDiagonalConcentration kernelMapMixture.{0}
    rowShiftDistanceContinuity

end RicciFlow.Bamler.Structure
